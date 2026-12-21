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



# ---------------------------------------------------------------- all 15 isogenies

# The codomain of an isogeny does not depend on the neutral element, but the
# kernels the formula can reach do: internally, we translate to the right
# even model to evaluate our kernels, if the kernel is odd
# WARNING: this implicitely makes a choice of translation!!

all_codomains = [ H.isogeny(ker).codomain().absolute_invariants() for label, ker in kernels]
assert len(all_codomains) == 15

# every codomain is one of the 15 Richelot isogenous surfaces, and all 15 occur
assert all(i in rich for i in all_codomains)
assert set(all_codomains) == set(rich)
print("exactly the 15 Richelot isogenous surfaces of H")
