"""
(5,5)-isogenies H.isogeny([K1, K2]), against a commuting square

        E1 x E2   --- Phi : (3^k,3^k) --->   H
           |                                  |
           | eps = eps1 x eps2 : (5,5)        | f
           v                                  v
       EE1 x EE2  --- Psi : (3^k,3^k) --->   H' = Psi.codomain()

so that ker f = Phi(ker eps) and f(Phi(x)) = Psi(eps(x)).  This needs rational 5-torsion, so the field
is not the one of common.sage: p + 1 = 4*5*3^k.
"""
import os
from isogeny_chain_dim2 import *

k = 4
p = 4 * 5 * 3^k - 1
F1 = GF(p)
R.<x> = F1[]
Fp.<om> = GF(p^2, modulus=x^2+x+1)
omega = om

seed = int(os.environ.get("SEED", 0))
set_random_seed(seed)
print("test_isogeny_55 (seed {})".format(seed))


def compute_33_chain(E1, E2, P1, P2, Q1, Q2, k, a, b, c):
    (Rk, Sk), (R_9, S_9) = translate_to_Hessian((P1, P2, Q1, Q2), k, (a, b, c), E1, E2)
    A = Rk._parent
    Phi = compute_isogeny_chain((Rk, Sk), (R_9, S_9), k - 1, (a, b, c))
    H2, H1 = A._elliptic_curves
    return Phi, H1, H2, A

while True:
    try:
        E1 = EllipticCurve(Fp, [1, 0])
        E2 = E1.isogeny(3^k * 5 * E1.random_element()).codomain()
        T1 = 4 * 3^k * E1.random_element()
        T2 = 4 * 3^k * E2.random_element()
        if T1.order() != 5 or T2.order() != 5:
            continue
        eps1, eps2 = E1.isogeny(T1), E2.isogeny(T2)
        EE1, EE2 = eps1.codomain(), eps2.codomain()

        P1, P2, Q1, Q2 = create_basis(E1, E2, k, omega=omega)
        a = ZZ.random_element(3^(k-1))
        b = 1 + 3*ZZ.random_element(3^(k-2))
        c = ZZ.random_element(3^(k-1))
        Phi, H1, H2, A = compute_33_chain(E1, E2, P1, P2, Q1, Q2, k, a, b, c)
        Psi, HH1, HH2, AA = compute_33_chain(EE1, EE2, eps1(P1), eps2(P2), eps1(Q1), eps2(Q2), k, a, b, c)
        H, Hp = Phi.codomain(), Psi.codomain()
        if not (H.is_irreducible() and Hp.is_irreducible()):
            continue
    except (ValueError, ZeroDivisionError, ArithmeticError, AssertionError):
        continue
    break

K1 = Phi(A([H2.zero(), H1.map_point(T1)]))
K2 = Phi(A([H2.map_point(T2), H1.zero()]))

def push(r1, r2):
    """ the images of (r1, r2) in H and of (eps1 r1, eps2 r2) in H' """
    return (Phi(A([H2.map_point(r2), H1.map_point(r1)])),
            Psi(AA([HH2.map_point(eps2(r2)), HH1.map_point(eps1(r1))])))


# ---------------------------------------------------------------- the isogeny

phi = H.isogeny([K1, K2])
C = phi.codomain()
assert phi.degree() == 25 and len(phi.kernel()) == 24
assert C.absolute_invariants() == Hp.absolute_invariants()
assert C.zero().same_point(Hp.zero()), "the codomain is H' itself"
print("codomain is H':", C == Hp)

# f(Phi(x)) = Psi(eps(x))
for _ in range(4):
    X, fX = push(E1.random_element(), E2.random_element())
    assert phi(X)._coords == phi(X)._coords and fX.same_point(Hp(phi(X)._coords))
print("f o Phi = Psi o eps")

# the kernel, and a homomorphism
for i in range(5):
    for j in range(5):
        assert phi(i*K1 + j*K2).is_zero()
X, Y = H.random_point(), H.random_point()
assert phi(X + Y) == phi(X) + phi(Y)
assert phi(H.zero()) == C.zero()
print("kernel, homomorphism")

# the natural zero is mapped to the natural zero
assert C.natural_zero().same_point(phi(H.natural_zero()))


# ---------------------------------------------------------------- pairings: e_n(f x, f y) = e_n(x, y)^5

# 4-torsion points from the 4-torsion of E1 and E2 (Phi is injective on them; the images of 3-torsion points
# span an isotropic subgroup of H[3], with all pairings trivial); the pairing of two of them can be trivial
cof = 5 * 3^k
for _ in range(50):
    X, _ = push(cof * E1.random_element(), cof * E2.random_element())
    Y, _ = push(cof * E1.random_element(), cof * E2.random_element())
    if X.weil_pairing(Y, 4) != 1:
        break
assert X.weil_pairing(Y, 4) != 1, "no pair of points with a non-trivial pairing found"
assert phi(X).weil_pairing(phi(Y), 4) == X.weil_pairing(Y, 4)^5
print("e_4(f x, f y) = e_4(x, y)^5")


# ---------------------------------------------------------------- bad kernels

# not isotropic: another 5-torsion point of E1 with e_5(T1, S1) != 1, over the same T2-part
while True:
    S1 = 4 * 3^k * E1.random_element()
    if S1.order() == 5 and T1.weil_pairing(S1, 5) != 1:
        break
K_bad = Phi(A([H2.zero(), H1.map_point(S1)]))
try:
    H.isogeny([K1, K_bad])
    raise AssertionError("a kernel that is not isotropic was accepted")
except ValueError:
    pass

# not independent, ell = 3, mixed orders
for bad in ([K1, 2*K1], [K1], [K1, K2, K1 + K2],
            [Phi(A([H2.zero(), H1.map_point(3^(k-1)*P1)])), Phi(A([H2.zero(), H1.map_point(3^(k-1)*Q1)]))],
            [K1, 3 * H.random_point()]):
    try:
        H.isogeny(bad)
        raise AssertionError("a bad kernel was accepted")
    except NotImplementedError:
        pass
print("bad kernels refused")

print("OK")
