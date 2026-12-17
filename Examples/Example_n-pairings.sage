from itertools import product

from isogeny_chain_dim2 import *

# Cubical n-Tate pairings on abelian surfaces in Hessian form.
# Run from the repository root:  sage Examples/Example_n-pairings.sage
#
# On any point X of A(Fq), and Q of order n:
#   X.tate_pairing(Q, n)          non-reduced Tate pairing e_n(Q, X)
#   X.reduced_tate_pairing(Q, n)  reduced Tate pairing, an n-th root of unity
#   X.tate_profile(B, n)          [reduced e_n(T, X) for T in B]
# See the section "Cubical arithmetic and n-pairings" in
# hessian_arithmetic_dim2.py for how this works.

k = 4
p = 32*5*3^k - 1                    # A(F_p^2) = (Z/(p+1))^4
F1 = GF(p)
R.<x> = F1[]
Fp.<om> = GF(p^2, modulus=x^2+x+1)
omega = om
q = p^2

E1 = EllipticCurve(Fp, [1,0])
# "random" isogenous curve with the same product structure
P = 3^5*E1.random_element()
E2 = E1.isogeny(P).codomain()

# symplectic 3^k-torsion basis
P1,P2,Q1,Q2 = create_basis(E1,E2,k,omega=omega)

# random kernel for a (3^k,3^k)-isogeny
a = ZZ.random_element(3^(k-1))
b = ZZ.random_element(3^(k-2))
c = ZZ.random_element(3^(k-1))
b = 1 + 3*b # need b!=0, so that the first isogeny is non-diagonal.

(R,S),(R_9,S_9) = translate_to_Hessian((P1,P2,Q1,Q2),k,(a,b,c),E1,E2)

A = R._parent      # the product E2 x E1 in Hessian form
H2,H1 = A._elliptic_curves

Phi = compute_isogeny_chain((R,S), (R_9,S_9), k-1, (a,b,c))
H = Phi.codomain() # a random Jacobian
assert H.is_irreducible()


##############################################################################
# 1. On the product A we can compare with Sage's Tate pairing on E2 x E1:
#    e_A((T2,T1), (X2,X1)) = e_E2(T2, X2) * e_E1(T1, X1)
##############################################################################

for n in [2, 3, 4, 6, 8, 9, 12, 24]:
    # basis of the n-torsion of E2 x E1
    U1, U2 = E2.torsion_basis(n)
    V1, V2 = E1.torsion_basis(n)
    basis = [A([H2(U1), H1(E1(0))]), A([H2(U2), H1(E1(0))]),
             A([H2(E2(0)), H1(V1)]), A([H2(E2(0)), H1(V2)])]

    for i in range(5):
        X2, X1 = E2.random_element(), E1.random_element()
        X = A([H2(X2), H1(X1)])
        sage_profile = [U1.tate_pairing(X2, n, 1, q=q), U2.tate_pairing(X2, n, 1, q=q),
                        V1.tate_pairing(X1, n, 1, q=q), V2.tate_pairing(X1, n, 1, q=q)]
        assert X.tate_profile(basis, n) == sage_profile

print("Tate pairings on the product agree with Sage")


##############################################################################
# 2. Degree-2 pairings: push a basis of A[2] through the (3^k,3^k)-isogeny.
#    Points with the same 2-profile on A have the same 2-profile on H.
##############################################################################

U1, U2 = E2.torsion_basis(2)
V1, V2 = E1.torsion_basis(2)
basis2_A = [A([H2(U1), H1(E1(0))]), A([H2(U2), H1(E1(0))]),
            A([H2(E2(0)), H1(V1)]), A([H2(E2(0)), H1(V2)])]
basis2_H = [Phi(T) for T in basis2_A]

for T in basis2_H:
    assert not T.is_zero()
    assert (2*T).is_zero()

for i in range(10):
    X = A([H2(E2.random_element()), H1(E1.random_element())])
    assert X.tate_profile(basis2_A, 2) == Phi(X).tate_profile(basis2_H, 2)

print("2-profiles are preserved by the isogeny")

while True:
    X = A([H2(E2.random_element()), H1(E1.random_element())])
    Y = Phi(X)
    if Y.tate_profile(basis2_H, 2) != [1, 1, 1, 1]:
        break
# Y now has non-trivial profile, we sample until Z has the same profile

while True:
    X = A([H2(E2.random_element()), H1(E1.random_element())])
    Z = Phi(X)
    if Y.tate_profile(basis2_H, 2) == Z.tate_profile(basis2_H, 2):
        break

# then they should be above the same two-torsion:
assert ((p+1) // 2)*Y == ((p+1) // 2)*Z

##############################################################################
# 3. The same for degree 4 and 8. Now the values themselves change:
#    Phi is a (3^(k-1),3^(k-1))-isogeny (its kernel is 3*<R,S>), so
#    Phi^dual o Phi = [3^(k-1)] and
#        e_H(Phi T, Phi X) = e_A(T, X)^(3^(k-1)).
##############################################################################

for n in [4, 8]:
    U1, U2 = E2.torsion_basis(n)
    V1, V2 = E1.torsion_basis(n)
    basis_A = [A([H2(U1), H1(E1(0))]), A([H2(U2), H1(E1(0))]),
               A([H2(E2(0)), H1(V1)]), A([H2(E2(0)), H1(V2)])]
    basis_H = [Phi(T) for T in basis_A]

    for i in range(5):
        X = A([H2(E2.random_element()), H1(E1.random_element())])
        profile_A = X.tate_profile(basis_A, n)
        profile_H = Phi(X).tate_profile(basis_H, n)
        assert profile_H == [e^(3^(k-1)) for e in profile_A]

print("4- and 8-profiles transform as e -> e^(3^(k-1)) under the isogeny")


##############################################################################
# 4. Checks on the Jacobian H itself, for degrees with and without 3:
#    bilinearity, and: trivial profile  <=>  divisible by n in H(Fq)
##############################################################################

N = p + 1

bases = {}
bases[3] = list(H.canonical_basis())      # P1, P2, Q1, Q2
bases[9] = list(H.covering_basis())       # 9-torsion above P1, P2, Q1, Q2
for n in [2, 4, 5, 8]:
    U1, U2 = E2.torsion_basis(n)
    V1, V2 = E1.torsion_basis(n)
    bases[n] = [Phi(A([H2(U1), H1(E1(0))])), Phi(A([H2(U2), H1(E1(0))])),
                Phi(A([H2(E2(0)), H1(V1)])), Phi(A([H2(E2(0)), H1(V2)]))]
bases[6] = [T2 + T3 for T2, T3 in zip(bases[2], bases[3])]   # CRT
bases[24] = [T8 + T3 for T8, T3 in zip(bases[8], bases[3])]  # CRT

for n in [2, 3, 4, 5, 6, 8, 9, 24]:
    basis = bases[n]
    trivial = [1, 1, 1, 1]

    # bilinearity in the second argument
    for i in range(3):
        X = H.random_point()
        Y = H.random_point()
        for e1, e2, e3 in zip(X.tate_profile(basis, n), Y.tate_profile(basis, n), (X+Y).tate_profile(basis, n)):
            assert e1*e2 == e3

    # bilinearity in the first argument
    X = H.random_point()
    T, U = basis[0], basis[2]
    assert X.reduced_tate_pairing(T+U, n) == X.reduced_tate_pairing(T, n) * X.reduced_tate_pairing(U, n)

    # divisibility
    # first casual check, but this almost always ends up in the else statement
    for i in range(5):
        X = H.random_point()
        if X.tate_profile(basis, n) == trivial:
            assert ((N // n)*X).is_zero()
        else:
            assert not ((N // n)*X).is_zero()
        assert (n*X).tate_profile(basis, n) == trivial

    #second stricter check, to force the first statement
    while True:
        X = H.random_point()
        if X.tate_profile(basis, n) == trivial:
            break
    assert ((N // n)*X).is_zero()

    print(f"n = {n}: bilinearity and divisibility are checked!")
