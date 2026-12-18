from itertools import product, permutations, combinations

from isogeny_chain_dim2 import *

k = 4
p = 8*3^k - 1
F1 = GF(p)
R.<x> = F1[]
Fp.<om> = GF(p^2, modulus=x^2+x+1)
omega = om

# p + 1 = 8*3^k, so the full 2-torsion is rational over Fp^2


# ---------------------------------------------------------------- helpers

def cubical_22_null(ker):
    """
    The cubical (2,2)-isogeny formula, evaluated at the origin: given a kernel
    {0, K1, K2, K1+K2} of J, return the nine coordinates of the theta null point
    of the codomain (point evaluation is not implemented yet).

    The formula takes excellent lifts K1~, K2~, K3~ of the three kernel points
    (so that [2]Ki~ = 0~) and sums their squares together with 0~.
    """
    K1 = ker[0].excellent_lift()
    K2 = ker[1].excellent_lift()
    K3 = (K1 + K2).excellent_lift()

    # excellent lifts of 2-torsion are only fixed up to mu_4, and the formula
    # squares them, so the three lifts must also be compatible: K1~ + K2~ = K3~
    # (cubically) up to a sign. K3~ -> i*K3~ flips this sign and stays excellent.
    defect = K3.get_ratio(K1.cubical_add(K2, K3))
    assert defect in (1, -1)
    if defect == -1:
        K3 = K3.scale(Fp(-1).sqrt())

    O = K1._parent.zero()
    null = [sum(K[i]^2 for K in [O, K1, K2, K3]) for i in range(9)]

    # Of the four sign choices with the right product, X^2 + K1^2 + K2^2 + K3^2
    # is not always the good one: now and then it is exactly 0. Another choice
    # with the same product (which is again a compatible system of lifts, and
    # gives the same codomain) then works.
    if all(v == 0 for v in null):
        null = [O[i]^2 - K1[i]^2 - K2[i]^2 + K3[i]^2 for i in range(9)]
    return null


def surface_from_null(coords):
    """
    Rebuild the surface whose theta null point is `coords` (Decru-Kunzweiler
    Prop. 3.8 and eq. 5), or None if `coords` is not a theta null point.
    """
    t0, t1, t2, t3, t4 = coords[0], coords[1], coords[3], coords[4], coords[5]
    try:
        f = lambda a, b, x, y, z: \
            -(a^3 + 2*b^3 - (x^3 + y^3 + z^3)) / (3*a*b^2 - 3*x*y*z)
        h = tuple(Fp(v) for v in
                  (1, f(t0, t1, t2, t3, t4), f(t0, t2, t1, t3, t4),
                      f(t0, t3, t1, t2, t4), f(t0, t4, t1, t2, t3)))
        x0, x1, x2, x3, x4 = h
        d = (4*x0^3 + x1^3 + x2^3 + x3^3 + x4^3,
             3*(x0*x1^2 + x2*x3*x4), 3*(x0*x2^2 + x1*x3*x4),
             3*(x0*x3^2 + x1*x2*x4), 3*(x0*x4^2 + x1*x2*x3))
        return AbelianSurfaceHessianForm([d, h], omega=omega, OO=list(coords))
    except (ZeroDivisionError, AssertionError, ValueError, TypeError):
        return None


def richelot_invariants(surface):
    """
    Absolute invariants of all (2,2)-isogenous surfaces, via Richelot: a maximal
    isotropic subgroup of J[2] is a factorisation f = f1*f2*f3 of the sextic into
    quadratics (15 of them), and the codomain is y^2 = g1*g2*g3 with
    g1 = (f2' f3 - f3' f2)/delta and cyclically. Degenerate cases (products of
    elliptic curves) are skipped.
    """
    f = surface.curve().hyperelliptic_polynomials()[0]
    x = f.parent().gen()
    lc = f.leading_coefficient()
    rts = f.roots(multiplicities=False)
    assert len(rts) == 6, "the sextic does not split over the base field"

    out = []
    for pair1 in combinations(range(6), 2):
        rest = [i for i in range(6) if i not in pair1]
        for pair2 in combinations(rest, 2):
            pair3 = tuple(i for i in rest if i not in pair2)
            if not (pair1[0] < pair2[0] < pair3[0]):
                continue
            quads = [(x - rts[i])*(x - rts[j]) for (i, j) in (pair1, pair2, pair3)]
            quads[0] = lc*quads[0]
            delta = matrix([[q[2], q[1], q[0]] for q in quads]).determinant()
            if delta == 0:
                continue
            g = [(quads[(i+1)%3].derivative()*quads[(i+2)%3]
                  - quads[(i+2)%3].derivative()*quads[(i+1)%3]) / delta
                 for i in range(3)]
            try:
                out.append(HyperellipticCurve(g[0]*g[1]*g[2]).absolute_igusa_invariants_kohel())
            except (ValueError, ArithmeticError):
                pass
    return out


# ---------------------------------------------------------------- the chain

# Occasionally one of the 15 codomains is a product of elliptic curves (the
# Richelot determinant vanishes), which the theta null point construction below
# does not handle, or the chain setup fails: just pick another chain then.
while True:
    try:
        E1 = EllipticCurve(Fp, [1,0])
        # "random" isogenous curve with the same product structure
        P = E1.random_element()
        E2 = E1.isogeny(P, algorithm='factored').codomain()

        P1,P2,Q1,Q2 = create_basis(E1,E2,k,omega=omega)

        a = ZZ.random_element(3^(k-1))
        b = ZZ.random_element(3^(k-2))
        c = ZZ.random_element(3^(k-1))
        b = 1 + 3*b # need b!=0, so that the first isogeny is non-diagonal.

        (R,S),(R_9,S_9) = translate_to_Hessian((P1,P2,Q1,Q2),k,(a,b,c),E1,E2)
        A = R._parent
        Phi = compute_isogeny_chain((R,S), (R_9,S_9), k-1, (a,b,c))

        H = Phi.codomain()
        H2,H1 = A._elliptic_curves

        rich = richelot_invariants(H)
    except (ValueError, ZeroDivisionError, ArithmeticError, AssertionError, NotImplementedError):
        # the chain setup also fails for an unlucky random kernel
        continue
    if len(rich) == 15:
        break


# ---------------------------------------------------------------- the 15 kernels

# the 2-torsion of E1 x E2 maps injectively to H[2], and the 15 maximal
# isotropic subgroups of H[2] are the images of the 15 subgroups of (E1 x E2)[2]
def lift(u, v):
    return Phi(A([H2(v), H1(u)]))

nz1 = list(E1.torsion_basis(2)); nz1.append(nz1[0] + nz1[1])
nz2 = list(E2.torsion_basis(2)); nz2.append(nz2[0] + nz2[1])

kernels = []
# 6 "graph" kernels {(T, alpha(T))}, one for each bijection alpha : E1[2] -> E2[2]
for s in permutations(range(3)):
    kernels.append(("graph " + str(s), (lift(nz1[0], nz2[s[0]]), lift(nz1[1], nz2[s[1]]))))
# 9 "product" kernels <(T1,0),(0,T2)>
for i in range(3):
    for j in range(3):
        kernels.append(("product " + str((i,j)), (lift(nz1[i], E2(0)), lift(E1(0), nz2[j]))))

# a 2-torsion point of H is odd if its first coordinate vanishes
def odd_count(ker):
    return sum(K[0] == 0 for K in (ker[0], ker[1], ker[0] + ker[1]))

print("number of odd points among the three nonzero kernel points:")
for label, ker in kernels:
    print("  {:16s} {}".format(label, odd_count(ker)))

# the formula needs excellent lifts, which odd 2-torsion does not have in a
# compatible way: it works exactly on the 6 kernels without odd points
even_kernels = [(label, ker) for label, ker in kernels if odd_count(ker) == 0]
assert len(even_kernels) == 6 and all(l.startswith("graph") for l, _ in even_kernels)


# ---------------------------------------------------------------- the 6 isogenies

codomains = []
for label, ker in even_kernels:
    B = surface_from_null(cubical_22_null(ker))
    assert B is not None, "no theta null point"
    codomains.append(B.absolute_invariants())
    print("{:16s} codomain is (2,2)-isogenous to H: {}".format(label, codomains[-1] in rich))

assert all(i in rich for i in codomains)
# different kernels give different codomains
assert len(set(codomains)) == 6
print("the 6 codomains are distinct Richelot isogenies of H")


# ---------------------------------------------------------------- an odd origin

# Moving the neutral element to an odd 2-torsion point T changes which points
# count as odd: now the origin itself is odd, and kernel points g become g + T.
# Every kernel then has exactly one odd point, so none is all-even. For a
# random chain the formula then gives no theta null point at all (we have seen
# one unusual chain out of twelve where some kernels do work).
T = H.odd_two_torsion_points()[0]
O, _ = H.to_odd(T)
works = 0
for label, (K1, K2) in kernels:
    ker_odd = [O((K + T)._coords) for K in (K1, K2)]
    assert odd_count(ker_odd) == 1
    works += surface_from_null(cubical_22_null(ker_odd)) is not None
print("odd origin: every kernel has exactly one odd point; theta null point for {} of 15 kernels".format(works))


# ---------------------------------------------------------------- all 15 isogenies

# The codomain of an isogeny does not depend on the neutral element, but the
# kernels the formula can reach do: moving to another EVEN two-torsion point S
# turns the kernel points g into g + S, and again exactly 6 of the 15 kernels
# have no odd point -- a different six. Over the 10 even origins we get
# 10 * 6 = 60 isogenies, covering all 15 kernels.
all_codomains = []
for S in H.even_two_torsion_points():
    S = H(S._coords)
    HS, _ = H.to_even(S)    # the same surface, with S as neutral element
    for label, (K1, K2) in kernels:
        ker_S = [HS((K + S)._coords) for K in (K1, K2)]
        if odd_count(ker_S) == 0:
            B = surface_from_null(cubical_22_null(ker_S))
            assert B is not None, "no theta null point"
            all_codomains.append(B.absolute_invariants())

assert len(all_codomains) == 60
# every codomain is one of the 15 Richelot isogenous surfaces, and all 15 occur
assert all(i in rich for i in all_codomains)
assert set(all_codomains) == set(rich) and len(rich) == 15
print("10 even models x 6 kernels = 60 codomains: exactly the 15 Richelot isogenous surfaces of H")
