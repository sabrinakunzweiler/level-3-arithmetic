"""
WIP: push ∞ = {X00 = 0} through the canonical (3,3)-isogeny pi: H -> H' = H/G, and look at the image.

Conjecture (see analyse_infinity.sage): ∞ = pi^{-1}(Theta') for a theta divisor Theta' of H', so that the image is
a genus 2 curve C' = Theta' in H', embedded by (the restriction of) the 3 Theta'-embedding of H', i.e. as a curve of
degree 6. This means:
  - the 3060 points of ∞ map to 340 points (G = ker pi has order 9, free)
  - the image spans a P^4: the 340 x 9 coordinate matrix has rank 5
  - the Hilbert function of the image is 6n - 1 (n >= 1): the monomials of degree n in the 9 coordinates,
    evaluated on the points, have rank 5, 11, 17, 23 for n = 1, 2, 3, 4  (Riemann-Roch on a genus 2 curve
    of degree 6, which is embedded by a complete linear system)
  - it contains the images of the 6 odd two-torsion points

Needs the saved points of WIP/infinity.sage (run, then save as shown there). We rebuild the same chain surface
(same seed) because canonical_isogeny() is fast on a surface that comes straight out of the chain, and slow on a
reloaded one (it has to recover a covering basis).

Run from the repo root:   PYTHONPATH=. sage -c "load('WIP/push_infinity.sage')"

Second mode, no saved points needed (only the chain), for a list of seeds:

    SEEDS=0,1,2,3,4 PYTHONPATH=. sage -c "load('WIP/push_infinity.sage')"

For each seed it tests ∞ = pi^{-1}(Theta') algebraically: Theta' = H' ∩ Lambda with Lambda = {X : u(X) ∝ h'},
u = (X00, X01+X02, X10+X20, X11+X22, X12+X21) and h' the Burkhardt point of H'. See pullback_test().
"""
import json
import os
import time
from collections import Counter
from itertools import combinations_with_replacement

from isogeny_chain_dim2 import *

p = int(os.environ.get("P", 53))
k = int(os.environ.get("K", 3))
seed = int(os.environ.get("SEED", 0))
set_random_seed(seed)
F1 = GF(p)
R.<x> = F1[]
Fp.<om> = GF(p^2, modulus=x^2+x+1)
omega = om
q = p^2
t_start = time.time()


# ----------------------------------------------------------------- the same chain surface as infinity.sage

def random_supersingular(E, steps):
    for i in range(steps):
        P, Q = E.torsion_basis(2)
        E = E.isogeny([P, Q, P + Q][ZZ.random_element(3)]).codomain()
    return E


def make_chain():
    while True:
        try:
            E1 = random_supersingular(EllipticCurve(Fp, [0, 1]), 4)
            E2 = random_supersingular(E1, 3)
            P1, P2, Q1, Q2 = create_basis(E1, E2, k, omega=omega)
            a = ZZ.random_element(3^(k-1))
            b = 1 + 3*ZZ.random_element(3^(k-2))
            c = ZZ.random_element(3^(k-1))
            (R_, S_), (R_9, S_9) = translate_to_Hessian((P1, P2, Q1, Q2), k, (a, b, c), E1, E2)
            Phi = compute_isogeny_chain((R_, S_), (R_9, S_9), k-1, (a, b, c))
            H = Phi.codomain()
            if not H.is_irreducible() or H.addition_matrix().is_zero():
                continue
            return E1, E2, H
        except (ValueError, ZeroDivisionError, ArithmeticError, AssertionError, NotImplementedError):
            continue


def pullback_test(H):
    """
    Algebraic test (over the algebraic closure, no points enumerated) that ∞ = {X00 = 0} on H is the preimage
    under pi: H -> H' = H/G of Theta' = H' ∩ Lambda, where Lambda = {u(X) ∝ h'} is built from H' alone.
    Returns a dict of the individual checks.
    """
    pi = H.canonical_isogeny()
    Hp = pi.codomain()
    res = {"H' irreducible": Hp.is_irreducible()}
    if not res["H' irreducible"]:
        return res
    R9 = PolynomialRing(Fp, "X", 9, order="degrevlex")
    Xs = R9.gens()

    def hilb_is(I, a, b):
        P = I.hilbert_polynomial()
        return P == a*P.parent().gen() + b

    # Lambda: the 4 relations h0*u_i - h_i*u_0 = 0
    hp = list(Hp._h)
    pairs = [(0,), (1, 2), (3, 6), (4, 8), (5, 7)]
    u = [sum(Xs[j] for j in pr) for pr in pairs]
    lam = [hp[0]*u[i] - hp[i]*u[0] for i in range(1, 5)]

    # Theta' = H' ∩ Lambda: a curve of degree 6 and arithmetic genus 2 (Hilbert polynomial 6t - 1)
    I_Hp = R9.ideal([eq(Xs) for eq in Hp._equations])
    I_theta = I_Hp + R9.ideal(lam)
    res["Theta': dim 2 (a curve), Hilbert polynomial 6t-1"] = I_theta.dimension() == 2 and hilb_is(I_theta, 6, -1)

    # pi = scale o DFT o cube, as polynomials; check against pi on a random point
    cubes = [x**3 for x in Xs]
    Dm = matrix(Fp, 9, 9)
    for j in range(9):
        e = [0]*9; e[j] = 1
        col = H([Fp(c) for c in e], check=False)._DFT()._coords
        for i in range(9): Dm[i, j] = col[i]
    sc = pi._scalars
    sc9 = [sc[0], sc[1], sc[1], sc[2], sc[3], sc[4], sc[2], sc[4], sc[3]]
    piX = [sc9[i]*sum(Dm[i, j]*cubes[j] for j in range(9)) for i in range(9)]
    Pt = H.random_point()
    vals = [f(*Pt._coords) for f in piX]
    Q = pi(Pt)._coords
    res["polynomial formula for pi agrees with pi"] = all(vals[i]*Q[j] == vals[j]*Q[i] for i in range(9) for j in range(9))

    # pull back: (the 4 cubics lam(pi(X))) + H, against ∞ = H + (X00)
    I_H = R9.ideal([eq(Xs) for eq in H._equations])
    I_inf = I_H + R9.ideal([Xs[0]])
    cubics = [sum(l.monomial_coefficient(Xs[i])*piX[i] for i in range(9)) for l in lam]
    I_pull = I_H + R9.ideal(cubics)
    GI = I_inf.groebner_basis()
    res["∞ ⊂ pi^-1(Theta'): the 4 cubics lie in (H, X00)"] = all(c.reduce(GI) == 0 for c in cubics)

    # pi^-1(Theta') ⊂ ∞: X00 in the radical of the pullback, i.e. 1 in I_pull + (X00*s - 1)
    S10 = PolynomialRing(Fp, 10, names=[str(g) for g in Xs] + ["s"], order="degrevlex")
    J = S10.ideal([S10(f) for f in I_pull.gens()] + [S10.gen(0)*S10.gen(9) - 1])
    res["pi^-1(Theta') ⊂ ∞: X00 in the radical"] = J.groebner_basis() == [1]

    res["both curves have Hilbert polynomial 18t-9"] = hilb_is(I_inf, 18, -9) and hilb_is(I_pull, 18, -9)
    return res


SEEDS = os.environ.get("SEEDS")
if SEEDS:
    for s in SEEDS.split(","):
        t0 = time.time()
        set_random_seed(int(s))
        E1, E2, H = make_chain()
        res = pullback_test(H)
        print("seed {}: {}  ({:.1f} s)".format(s, "ALL OK" if all(res.values()) else "FAILED", time.time() - t0), flush=True)
        for name, ok in res.items():
            if not ok or len(SEEDS.split(",")) == 1:
                print("    {}: {}".format(name, ok))
    raise SystemExit

E1, E2, H = make_chain()
Z = H.zero()

path = "WIP/infinity_p{}_k{}_seed{}.json".format(p, k, seed)
with open(path) as f:
    data = json.load(f)
polylist = lambda v: [int(c) for c in v.polynomial().padded_list(2)]
assert [polylist(v) for v in H._h] == data["h"] and [polylist(v) for v in H._d] == data["d"], \
    "the rebuilt surface is not the one that was saved"
assert [polylist(v) for v in Z._coords] == data["zero"]
D = [H([Fp(c) for c in P], check=False) for P in data["infinity"]]
print("rebuilt the saved surface, and loaded {} points of ∞".format(len(D)), flush=True)


def key(P):
    c = P._coords
    i = next(i for i in range(9) if c[i] != 0)
    return tuple(v/c[i] for v in c)


# ----------------------------------------------------------------- the canonical isogeny

t0 = time.time()
pi = H.canonical_isogeny()
Hp = pi.codomain()
print("canonical isogeny pi: H -> H' = H/G computed in {:.1f} s".format(time.time() - t0))
print("H' =", Hp)
print("H' irreducible: {}, pi(zero) is the zero of H': {}".format(
    Hp.is_irreducible(), key(pi(Z)) == key(Hp.zero())), flush=True)

t0 = time.time()
images = {}
for n, P in enumerate(D):
    Q = pi(P)
    images.setdefault(key(Q), []).append(key(P))
    if n == 20:
        print("    (about {:.0f} s for all points)".format((time.time() - t0)/21*len(D)), flush=True)
print("pi maps the {} points of ∞ to {} distinct points of H' ({:.0f} s)".format(
    len(D), len(images), time.time() - t0), flush=True)
print("   fibres of size", dict(Counter(len(v) for v in images.values())))
IM = [Hp(list(c), check=True) for c in images]      # these are points of H'
assert all(eq(P._coords) == 0 for P in IM[:50] for eq in Hp._equations)


# ----------------------------------------------------------------- geometry of the image

def coordinate_rank(points, degree):
    """ rank of the matrix of all monomials of the given degree, evaluated on the points """
    monos = list(combinations_with_replacement(range(9), degree))
    M = matrix(Fp, [[prod(P._coords[i] for i in m) for m in monos] for P in points])
    return M.rank()


names = ["00", "01", "02", "10", "11", "12", "20", "21", "22"]
print("\nthe image C' = pi(∞) in H':")
hilbert = [coordinate_rank(IM, n) for n in (1, 2, 3)]
print("  rank of the evaluation of monomials of degree 1, 2, 3 on the {} image points: {}".format(len(IM), hilbert))
print("  (a genus 2 curve embedded with degree 6 has 5, 11, 17)")

# linear relations between the coordinates on the image
M1 = matrix(Fp, [list(P._coords) for P in IM])
rels = M1.right_kernel().basis()
print("  the image lies in {} independent hyperplanes of P^8; the relations (coefficients of X{}):".format(len(rels), ", X".join(names)))
for r in matrix(Fp, rels).echelon_form().rows():
    print("    ", [str(c) for c in r])

# two-torsion points of H'
odd_p, even_p = Hp.odd_two_torsion_points(), Hp.even_two_torsion_points()
tors = {key(T): "odd{}".format(i) for i, T in enumerate(odd_p)}
tors.update({key(S): ("zero" if key(S) == key(Hp.zero()) else "even{}".format(i)) for i, S in enumerate(even_p)})
on_image = sorted(tors[kk] for kk in images if kk in tors)
print("  two-torsion points of H' on the image:", on_image)
print("  images of the 6 odd two-torsion points of H:", sorted(tors.get(key(pi(T)), "not two-torsion") for T in H.odd_two_torsion_points()))

# the coordinate hyperplane sections of H' (degree 6 each, if the image is a curve of degree 6)
print("  image points on each coordinate hyperplane of H':",
      {names[j]: sum(1 for P in IM if P._coords[j] == 0) for j in range(9)})

# the curve of H'
C = Hp.curve()
Nq = C.count_points(1)[0]
print("  the genus 2 curve C' of H' has {} points over F_q; the image has {} (= {} rational points of the "
      "cover with trivial torsor class, about 1/9 of them: {:.0f})".format(Nq, len(IM), len(IM), float(Nq/9)))

print("\nDone in {:.0f} s".format(time.time() - t_start))
