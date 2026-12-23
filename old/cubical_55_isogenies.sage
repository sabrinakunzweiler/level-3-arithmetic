"""
Cubical (5,5)-isogenies on level-3 (Hessian) abelian surfaces: first goal, the codomain.

Commuting square (the same idea as for (2,2)), so that no formula is involved in the ground truth:

        E1 x E2   --- Phi : (3^k,3^k) --->   H
           |                                  |
           | eps = eps1 x eps2 : (5,5)        | f : the (5,5)-isogeny we want
           v                                  v
       EE1 x EE2  --- Psi : (3^k,3^k) --->   H' = Psi.codomain()

with ker f = Phi(ker eps) = <Phi(T1,0), Phi(0,T2)> and the chain Psi built on the images of the basis.

The formula is the trace formula of the (2,2) case with squares replaced by 5th powers:

        f(P~) = sum over g in ker of  (P~ + g~)^5,       in particular   0~_{H'} = sum over g in ker of  g~^5.

The lifts g~ (compare the (2,2) case, where the lift of K1+K2 had to be corrected by a sign): for an odd
prime ell > 3 the excellent lift of an ell-torsion point is pinned up to ell-th roots of unity only, not up
to ell^2-th roots: ell*P~ = 0~ leaves mu_{ell^2}, but (ell+1)*P~ = P~ cuts it down to mu_ell.  An ell-th
power does not see mu_ell, so no compatibility has to be arranged: three excellent lifts, of K1, K2 and
D = K1 - K2, and the cubical additions fill the whole grid of the lifts of i*K1 + j*K2.

Run from the repository root with
    PYTHONPATH=. sage -c "load('WIP/cubical_55_isogenies.sage')"
"""

import os
from isogeny_chain_dim2 import *
from hessian_isogenies_dim2 import surface_from_zero

ell = 5
k = 4
p = 4 * ell * 3^k - 1                 # p + 1 = 4*5*3^k: the 5- and 3^k-torsion of E(Fp^2) is rational
assert is_prime(p)
F1 = GF(p)
R.<x> = F1[]
Fp.<om> = GF(p^2, modulus=x^2+x+1)
omega = om
set_random_seed(int(os.environ.get("SEED", 0)))


# ---------------------------------------------------------------- the commuting square

def compute_33_chain(E1, E2, P1, P2, Q1, Q2, k, a, b, c):
    (Rk, Sk), (R_9, S_9) = translate_to_Hessian((P1, P2, Q1, Q2), k, (a, b, c), E1, E2)
    A = Rk._parent
    Phi = compute_isogeny_chain((Rk, Sk), (R_9, S_9), k - 1, (a, b, c))
    H2, H1 = A._elliptic_curves
    return Phi, H1, H2, A

while True:
    try:
        E1 = EllipticCurve(Fp, [1, 0])
        E2 = E1.isogeny(3^k * ell * E1.random_element()).codomain()
        # (T1, 0) and (0, T2): a product kernel of eps, the diagonal (5,5)-isogeny
        T1 = 4 * 3^k * E1.random_element()
        T2 = 4 * 3^k * E2.random_element()
        if T1.order() != ell or T2.order() != ell:
            continue
        eps1, eps2 = E1.isogeny(T1), E2.isogeny(T2)
        EE1, EE2 = eps1.codomain(), eps2.codomain()

        P1, P2, Q1, Q2 = create_basis(E1, E2, k, omega=omega)
        a = ZZ.random_element(3^(k-1))
        b = 1 + 3*ZZ.random_element(3^(k-2))        # b != 0: first step non-diagonal
        c = ZZ.random_element(3^(k-1))

        Phi, H1, H2, A = compute_33_chain(E1, E2, P1, P2, Q1, Q2, k, a, b, c)
        Psi, HH1, HH2, AA = compute_33_chain(EE1, EE2, eps1(P1), eps2(P2), eps1(Q1), eps2(Q2), k, a, b, c)
        H, Hp = Phi.codomain(), Psi.codomain()
        if not (H.is_irreducible() and Hp.is_irreducible()):
            continue
    except (ValueError, ZeroDivisionError, ArithmeticError, AssertionError):
        continue
    break

print("H  =", H)
print("H' =", Hp)

# the generators of the kernel of f on H
K1 = Phi(A([H2.zero(), H1.map_point(T1)]))
K2 = Phi(A([H2.map_point(T2), H1.zero()]))
assert K1.order() == ell and K2.order() == ell
assert K1.weil_pairing(K2, ell) == 1
assert K2 not in [i*K1 for i in range(ell)]

# ---------------------------------------------------------------- the lifts of the kernel, relative to P

def relative_lifts(ker, P=None):
    """
    The lifts of all P + i*K1 + j*K2, 0 <= i, j < ell, relative to P~, as dictionaries (points, sigma) with keys
    (i,j): the lift is s*point with s^ell = sigma. For P = None we take P = 0~, and these are the excellent lifts
    of the points of the kernel (sigma = 1).

    INPUT: the generators ker = [K1, K2] of the kernel, and P~.

    Three excellent lifts A1, A2, D of K1, K2 and D = K1-K2 (pinned up to mu_ell, which changes neither sigma nor
    any ell-th power), and the lifts of P+K1, P+K2, P+D: these are mu*(P+g) with mu^ell = lam, a root we often
    can't take. We only need ell-th powers, so we keep the pair (point, sigma) with s^ell = sigma: by homogeneity
    of cADD (degree 2 in the first argument, -1 in the difference), adding the excellent lift of g to (s_a*a, s_c*c)
    gives s_a^2/s_c * cADD(a, g, c), so sigma_new = sigma_a^2 / sigma_c, again without roots.
    """
    K1, K2 = ker
    if P is None:
        P = K1._parent.zero()
    A1, A2, D = [K.excellent_lift() for K in (K1, K2, K1 - K2)]

    rel = {(0, 0): P, (1, 0): P + A1, (0, 1): P + A2, (1, ell-1): P + D}
    sigma = {(0, 0): 1}
    for g, Kg in [((1, 0), A1), ((0, 1), A2), ((1, ell-1), D)]:
        sigma[g] = P.get_ratio(Kg.cubical_three_point_ladder(P, rel[g], ell)[1])     # lam

    def add(new, x, Kg, d):
        # P+new = cADD(P+x, g, P+d), with the excellent lift Kg of g
        rel[new] = rel[x].cADD(Kg, rel[d])
        sigma[new] = sigma[x]^2 / sigma[d]

    for i in range(1, ell - 1):                                      # axes
        add((i+1, 0), (i, 0), A1, (i-1, 0))
    for j in range(1, ell - 1):
        add((0, j+1), (0, j), A2, (0, j-1))
    add((1, 1), (1, 0), A2, (1, ell-1))                              # the column i = 1, from (1,0), (1,1) and (1,-1)
    for j in range(1, ell - 2):
        add((1, j+1), (1, j), A2, (1, j-1))
    for i in range(1, ell - 1):                                      # the rows
        for j in range(1, ell):
            add((i+1, j), (i, j), A1, (i-1, j))
    return rel, sigma


def cubical_55(ker, P=None):
    """
    The cubical (5,5)-formula: the nine coordinates of f(P), or of the theta null point of the codomain if P is None.
    """
    rel, sigma = relative_lifts(ker, P)
    return [sum(sigma[g]*L._coords[m]^ell for g, L in rel.items()) for m in range(9)]


# sanity check: for P = 0~ these are the excellent lifts of the points of the kernel
rel0, sigma0 = relative_lifts([K1, K2])
assert all(s == 1 for s in sigma0.values())
assert all(rel0[(i, j)].same_point(i*K1 + j*K2) for (i, j) in rel0)


# ---------------------------------------------------------------- the codomain

# 0~ of H' is the sum of the 5th powers of the lifts of the kernel
null_point = cubical_55([K1, K2])
print("proportional to the null point of H':", Hp.zero().same_point(Hp(null_point)))

# the codomain has the twisted omega: ell = 2 mod 3, so H'._omega = omega^ell
B = surface_from_zero(null_point, omega^ell)
print("the surface with this null point is H':", B == Hp)


# ---------------------------------------------------------------- evaluation

# a point P of H that came out of the square, so that we know f(P) = Psi(eps(P))
r1, r2 = E1.random_element(), E2.random_element()
P = Phi(A([H2.map_point(r2), H1.map_point(r1)]))
fP = Psi(AA([HH2.map_point(eps2(r2)), HH1.map_point(eps1(r1))]))

eval_point = cubical_55([K1, K2], P)
print("f(P) = Psi(eps(P)):", fP.same_point(Hp(eval_point)))

# sanity check: sigma*point^5 is lam*(P+g)^5, with lam defined directly by the excellent lift of g
rel, sigma = relative_lifts([K1, K2], P)
for (i, j) in rel:
    if (i, j) != (0, 0):
        G = i*K1 + j*K2
        PG = P + G
        lam = P.get_ratio(G.excellent_lift().cubical_three_point_ladder(P, PG, ell)[1])
        assert [sigma[(i, j)]*c^ell for c in rel[(i, j)]._coords] == [lam*c^ell for c in PG._coords]
