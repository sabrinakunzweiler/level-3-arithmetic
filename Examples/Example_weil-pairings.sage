from itertools import product

from isogeny_chain_dim2 import *

# Cubical n-Weil pairings on abelian surfaces in Hessian form.
# Run from the repository root:  sage Examples/Example_weil-pairings.sage
#
# For P, Q of order dividing n:
#   P.weil_pairing(Q, n)   the Weil pairing e_n(P, Q), computed as the ratio of
#                          two cubical Tate pairings (same lifts of P, Q, P+Q)
#
# We take n-torsion bases on the product E2 x E1, push them through a random
# isogeny to a Jacobian H, and turn them into a symplectic basis of H[n].
# We verify this basis by checking that it generates n^4 points of order n.

k = 4
p = 8*3^k - 1                    # p + 1 = 8 * 3^k, so A(F_p^2) = (Z/(p+1))^4
F1 = GF(p)
R.<x> = F1[]
Fp.<om> = GF(p^2, modulus=x^2+x+1)
omega = om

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

# Phi is a (3^(k-1),3^(k-1))-isogeny (its kernel is 3*<R,S>)
Phi = compute_isogeny_chain((R,S), (R_9,S_9), k-1, (a,b,c))
H = Phi.codomain() # a random Jacobian
assert H.is_irreducible()


def dlog(e, zeta, n):
    """ i such that e = zeta^i (n is small) """
    return [zeta^i for i in range(n)].index(e)


def symplectic_basis(G, n):
    """
    Given 4 points G generating the n-torsion (n a prime power), return
    P1, P2, Q1, Q2, zeta with e(P1,Q1) = e(P2,Q2) = zeta of order n,
    and all other pairings between basis elements trivial.
    """
    # find a pair with a pairing of order n
    for i, j in [(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]:
        zeta = G[i].weil_pairing(G[j], n)
        if zeta.multiplicative_order() == n:
            break
    P1, Q1 = G[i], G[j]

    # make the other two points orthogonal to P1 and Q1
    rest = []
    for l in range(4):
        if l in (i, j):
            continue
        Rl = G[l]
        x = dlog(Rl.weil_pairing(Q1, n), zeta, n)
        y = dlog(Rl.weil_pairing(P1, n), zeta, n)
        rest.append(Rl - x*P1 + y*Q1)
    P2, Q2 = rest

    # rescale Q2 such that e(P2, Q2) = zeta
    u = dlog(P2.weil_pairing(Q2, n), zeta, n)
    Q2 = inverse_mod(u, n)*Q2
    return P1, P2, Q1, Q2, zeta


def generated_points(basis, n):
    """ all points a*P1 + b*P2 + c*Q1 + d*Q2, as normalised coordinates """
    points = [H.zero()]
    for T in basis:
        new_points = []
        for X in points:
            for i in range(n):
                new_points.append(X)
                X = X + T
        points = new_points
    return set(X.normalize()._coords for X in points)


##############################################################################
# 1. On the product A we can compare with Sage's Weil pairing on E2 x E1:
#    e_A((X2,X1), (Y2,Y1)) = e_E2(X2, Y2) * e_E1(X1, Y1)
##############################################################################

N = p + 1
for n in [2, 3, 4, 6, 8, 9, 24]:
    for i in range(5):
        X2, X1 = (N//n)*E2.random_element(), (N//n)*E1.random_element()
        Y2, Y1 = (N//n)*E2.random_element(), (N//n)*E1.random_element()
        X = A([H2(X2), H1(X1)])
        Y = A([H2(Y2), H1(Y1)])
        assert X.weil_pairing(Y, n) == X2.weil_pairing(Y2, n) * X1.weil_pairing(Y1, n)

print("Weil pairings on the product agree with Sage")


##############################################################################
# 2. n = 2, 4, 8: push a basis of A[n] through Phi (Phi is injective on A[n],
#    since n is coprime to 3), check the pairings, and derive a symplectic
#    basis of H[n].
#    Since Phi^dual o Phi = [3^(k-1)]:  e_H(Phi X, Phi Y) = e_A(X, Y)^(3^(k-1))
##############################################################################

for n in [2, 4, 8]:
    U1, U2 = E2.torsion_basis(n)
    V1, V2 = E1.torsion_basis(n)
    basis_A = [A([H2(U1), H1(E1(0))]), A([H2(U2), H1(E1(0))]),
               A([H2(E2(0)), H1(V1)]), A([H2(E2(0)), H1(V2)])]
    basis_H = [Phi(T) for T in basis_A]

    # compatibility with the isogeny
    for i in range(4):
        for j in range(4):
            eA = basis_A[i].weil_pairing(basis_A[j], n)
            eH = basis_H[i].weil_pairing(basis_H[j], n)
            assert eH == eA^(3^(k-1))

    # symplectic basis of H[n]
    sP1, sP2, sQ1, sQ2, zeta = symplectic_basis(basis_H, n)
    assert sP1.weil_pairing(sQ1, n) == zeta
    assert sP2.weil_pairing(sQ2, n) == zeta
    assert sP1.weil_pairing(sP2, n) == 1
    assert sQ1.weil_pairing(sQ2, n) == 1
    assert sP1.weil_pairing(sQ2, n) == 1
    assert sP2.weil_pairing(sQ1, n) == 1

    # each basis element has order n, and together they generate n^4 points
    for T in [sP1, sP2, sQ1, sQ2]:
        assert (n*T).is_zero()
        assert not ((n//2)*T).is_zero()
    assert len(generated_points([sP1, sP2, sQ1, sQ2], n)) == n^4

    print(f"n = {n}: symplectic basis of H[{n}] found, generating {n}^4 points")


##############################################################################
# 3. n = 3, 9: Phi kills part of the 3-power torsion, so we start on H itself.
#    The canonical basis (P1, P2, Q1, Q2) of H[3] is already symplectic;
#    the covering basis gives H[9].
##############################################################################

cP1, cP2, cQ1, cQ2 = H.canonical_basis()
assert cP1.weil_pairing(cQ1, 3) == om^2
assert cP2.weil_pairing(cQ2, 3) == om^2
assert cP1.weil_pairing(cP2, 3) == 1
assert cQ1.weil_pairing(cQ2, 3) == 1
assert cP1.weil_pairing(cQ2, 3) == 1
assert cP2.weil_pairing(cQ1, 3) == 1
assert len(generated_points([cP1, cP2, cQ1, cQ2], 3)) == 3^4
print("n = 3: the canonical basis of H[3] is symplectic, generating 3^4 points")

basis9 = list(H.covering_basis())
sP1, sP2, sQ1, sQ2, zeta = symplectic_basis(basis9, 9)
assert sP1.weil_pairing(sQ1, 9) == zeta
assert sP2.weil_pairing(sQ2, 9) == zeta
assert sP1.weil_pairing(sP2, 9) == 1
assert sQ1.weil_pairing(sQ2, 9) == 1
assert sP1.weil_pairing(sQ2, 9) == 1
assert sP2.weil_pairing(sQ1, 9) == 1
for T in [sP1, sP2, sQ1, sQ2]:
    assert (9*T).is_zero()
    assert not (3*T).is_zero()
assert len(generated_points([sP1, sP2, sQ1, sQ2], 9)) == 9^4
print("n = 9: symplectic basis of H[9] found, generating 9^4 points")

# compatibility between levels: e_9(X, Y)^3 = e_3(3X, 3Y)  for X, Y in H[9]
for X, Y in [(sP1, sQ1), (sP2, sQ2), (sP1 + sQ2, sQ1 + sP2)]:
    assert X.weil_pairing(Y, 9)^3 == (3*X).weil_pairing(3*Y, 3)
print("compatibility e_9(X, Y)^3 = e_3(3X, 3Y) is checked!")
