"""
WIP: the locus  ∞ = { X00 = 0 }  on a (generic) Hessian surface, and what it looks like in an odd model.

Facts we use / expect
  - The nine hyperplane sections X_ij = 0 are the translates of ∞ by the three-torsion points, and
    ∞ is a curve in |3 Theta|: degree (3 Theta)^2 = 18 in P^8, arithmetic genus 10.
  - ∞ contains the 6 odd two-torsion points, and (for a surface that is not (3,3)-split) none of the 10
    even ones. A natural zero with X00 = 0 means that the surface is (3,3)-split: this is what happens for
    the chain with k = 2, which is a single (3,3)-isogeny. So we take k = 3 (two (3,3)-steps), where the
    natural zero has X00 != 0.
  - In the odd model with neutral element T (an odd two-torsion point), the neutral element is on ∞.

How we find ∞(F_q): H(F_q) has about q^2 points (54^4 = 8.5 million for p = 53), too many to list, but
∞ has only about q of them. We slice the curve: with two random linear forms m, l, the fibre
{m = 1, l = t} over each t in F_q is a zero dimensional system (of degree 18 in general), in shape position:
one univariate polynomial of degree 18 and the other coordinates linear in it. So each fibre costs a
Groebner basis, FGLM and a root finding (about 25 ms), and F_q has 2809 elements. The points with m = 0 are
found separately.

Run from the repo root:   PYTHONPATH=. sage -c "load('WIP/infinity.sage')"
(SEED=n another surface, P=n the prime (3^K | p+1, p = 2 mod 3), K=n the chain length (K=2 is (3,3)-split,
CHECK=1 repeats the enumeration with other random forms to check that nothing is missed.)
"""
import os
import random
import time
from collections import Counter

from isogeny_chain_dim2 import *

p = int(os.environ.get("P", 53))
k = int(os.environ.get("K", 3))
assert (p + 1) % 3^k == 0 and p % 3 == 2
seed = int(os.environ.get("SEED", 0))
set_random_seed(seed)
random.seed(seed)
F1 = GF(p)
R.<x> = F1[]
Fp.<om> = GF(p^2, modulus=x^2+x+1)
omega = om
q = p^2
t_start = time.time()
print("The locus X00 = 0 on a Hessian surface from a chain with k = {} over F_{}^2 = F_{} (seed {})".format(
    k, p, q, seed))


# ----------------------------------------------------------------- the usual chain

def random_supersingular(E, steps):
    """ a random walk of 2-isogenies; j = 0 is supersingular for p = 2 mod 3, and so is everything near it """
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


E1, E2, H = make_chain()
Z = H.zero()
K = H._base_ring
print(H)
print("  natural zero has X00 = 0 (so the surface is (3,3)-split): {}".format(Z[0] == 0))
evens, odds = H.even_two_torsion_points(), H.odd_two_torsion_points()
print("  {} even and {} odd two-torsion points over F_q".format(len(evens), len(odds)))


def key(P):
    """ normalised coordinates, to put points in a dictionary """
    c = P._coords
    i = next(i for i in range(9) if c[i] != 0)
    return tuple(v/c[i] for v in c)


# ----------------------------------------------------------------- the locus X_coord = 0

def solve_shape(Gl, ys):
    """
    The solutions in K of a zero dimensional ideal in shape position, from a lexicographic Groebner basis:
    one univariate polynomial in the last variable, and for every other variable y_i a generator c*y_i + h(y_last).
    Returns None if the basis does not have this form.
    """
    last = ys[-1]
    univariate = [g for g in Gl if all(v == last for v in g.variables())]
    if len(univariate) != 1:
        return None
    f = univariate[0]
    if f.degree() < 1:
        return None
    lin = {}
    for g in Gl:
        if g == f:
            continue
        v = g.lm().variables()
        if len(v) != 1 or g.degree(v[0]) != 1:
            return None
        i = ys.index(v[0])
        c = g.coefficient({v[0]: 1})
        if c.degree() != 0:
            return None
        lin[i] = (g, c.constant_coefficient())
    if len(lin) != len(ys) - 1:
        return None
    sols = []
    for r in f.univariate_polynomial().roots(multiplicities=False):
        y = [K.zero()] * len(ys)
        y[-1] = r
        for i, (g, c) in lin.items():
            y[i] = -g(*([K.zero()] * (len(ys) - 1) + [r])) / c
        sols.append(y)
    return sols


def locus(H, coord=0, verbose=True):
    """ all points of H(F_q) with X_coord = 0 """
    S = PolynomialRing(K, "y", 8)
    ys = list(S.gens())
    X = tuple(ys[:coord]) + (S.zero(),) + tuple(ys[coord:])
    eqs = [e for e in (eq(X) for eq in H._equations) if e != 0]

    def point(y):
        coords = tuple(y[:coord]) + (K.zero(),) + tuple(y[coord:])
        return H(coords)

    m = sum(K.random_element() * y for y in ys)
    l = sum(K.random_element() * y for y in ys)
    found, fallback = {}, 0
    t0 = time.time()

    def record(y):
        P = point(y)
        found[key(P)] = P

    for n, t in enumerate(K):
        I = S.ideal(eqs + [m - 1, l - t])
        G = I.groebner_basis()
        if len(G) == 1 and G[0].is_one():
            continue
        sols = None
        if I.vector_space_dimension() > 0:
            sols = solve_shape(I.transformed_basis("fglm"), ys)
        if sols is None:        # not in shape position, or not zero dimensional: slow but safe
            fallback += 1
            sols = [[v[y] for y in ys] for v in I.variety()]
        for y in sols:
            record(y)
        if verbose and n % 500 == 0:
            print("    t = #{}: {} points so far ({:.0f} s)".format(n, len(found), time.time() - t0), flush=True)
    # the points with m = 0 are not on any fibre above
    m2 = sum(K.random_element() * y for y in ys)
    for v in S.ideal(eqs + [m, m2 - 1]).variety():
        record([v[y] for y in ys])
    if verbose:
        print("    {} points, {} fibres not in shape position ({:.0f} s)".format(
            len(found), fallback, time.time() - t0))
    return found


print("\nFinding ∞ = {X00 = 0} ...", flush=True)
infinity = locus(H)
D = list(infinity.values())
Dkeys = set(infinity)
if os.environ.get("CHECK") == "1":
    again = locus(H)
    assert set(again) == Dkeys, "the two slicings give different sets!"
    print("  CHECK: a second slicing with other random forms gives the same {} points".format(len(Dkeys)))


# ----------------------------------------------------------------- size and shape of ∞

names = ["00", "01", "02", "10", "11", "12", "20", "21", "22"]
print("\n|∞(F_q)| = {}   (q = {}, q + 1 = {}, (|∞| - q - 1)/sqrt(q) = {:.2f})".format(
    len(D), q, q + 1, float((len(D) - q - 1)/sqrt(q))))
C = H.curve()
N1 = C.count_points(1)[0]
print("  the genus 2 curve of H has {} points; for comparison 3*#C = {}".format(N1, 3*N1))
assert all(key(-P) in Dkeys for P in D), "∞ is not closed under negation"
print("  closed under negation")

zeros = Counter(sum(1 for v in P._coords if v == 0) for P in D)
print("  number of vanishing coordinates:", dict(sorted(zeros.items())))
print("  points of ∞ on another coordinate hyperplane X_ij = 0 (the translates of ∞ by H[3]; the intersection "
      "number is 18):")
print("    ", {names[j]: sum(1 for P in D if P._coords[j] == 0) for j in range(1, 9)})

# singular points of ∞ = H meet {X00 = 0}: the rank of the Jacobian of the 13 equations is 6 on the cone
# over H (a smooth surface), and 7 after adding dX00 unless the hyperplane contains the tangent space
gradients = [eq.gradient() for eq in H._equations]


def is_singular_on_infinity(P):
    c = P._coords
    rows = [[g(*c) for g in grads] for grads in gradients]
    rows.append([1] + [0] * 8)
    return matrix(K, rows).rank() == matrix(K, rows[:-1]).rank()


singular = [P for P in D if is_singular_on_infinity(P)]
print("  singular points of ∞ over F_q: {}".format(len(singular)))

# which two-torsion points lie on ∞
print("  two-torsion points on ∞: {} of the {} odd, {} of the {} even".format(
    sum(key(T) in Dkeys for T in odds), len(odds), sum(key(S) in Dkeys for S in evens), len(evens)))
print("  of the odd ones, singular on ∞: {}".format(sum(is_singular_on_infinity(T) for T in odds if key(T) in Dkeys)))


# ----------------------------------------------------------------- the odd model

T = odds[0]
O, _ = H.to_odd(T), None
print("\nThe odd model with neutral element T = {}".format(T))
print("  T is on ∞: {}".format(key(T) in Dkeys))
OZ = O.zero()


def odd_point(P):
    return O(P._coords)


Do = [odd_point(P) for P in D]


def order(P, Zero, n):
    """ the order of P (in the group with neutral element Zero), which divides n """
    for d in divisors(n):
        if key(d*P) == key(Zero):
            return d


n = (p + 1)^1     # the exponent of H(F_q) is p + 1 for a supersingular surface
sample = random.sample(range(len(D)), min(150, len(D)))
orders_even = Counter(order(D[i], Z, n) for i in sample)
orders_odd = Counter(order(Do[i], OZ, n) for i in sample)
print("  orders of {} random points of ∞, in the natural even model: {}".format(len(sample), dict(sorted(orders_even.items()))))
print("  the same points in the odd model:                           {}".format(dict(sorted(orders_odd.items()))))

# is ∞ closed under the group law? (it is not a subgroup, so we expect ~|∞|/q^2 of the sums to be on it)
pairs = [(random.randrange(len(D)), random.randrange(len(D))) for i in range(300)]
sums_even = sum(1 for (i, j) in pairs if key(D[i] + D[j])[0] == 0)
sums_odd = sum(1 for (i, j) in pairs if key(Do[i] + Do[j])[0] == 0)
print("  P + Q on ∞ for P, Q on ∞: {} of {} in the even model, {} of {} in the odd model".format(
    sums_even, len(pairs), sums_odd, len(pairs)))

# translation invariance of ∞ under the odd two-torsion points, in the odd model
for T2 in odds:
    shifted = sum(1 for P in Do[:200] if key(P + odd_point(T2))[0] == 0)
    print("  P (+) T' on ∞, for T' = {}...: {} of {} points P of ∞".format(
        str(T2)[:18], shifted, len(Do[:200])))
    break

# three-torsion points (with respect to the neutral element of the model)
three = []
tries = 0
while len(three) < 80 and tries < 3000:
    tries += 1
    Q = ((p + 1)//3) * H.random_point()
    if key(Q) != key(Z) and key(Q) not in {key(t) for t in three}:
        three.append(Q)
print("  {} three-torsion points found; on ∞: {} (natural model), {} (translated by T, the odd model)".format(
    len(three), sum(key(t) in Dkeys for t in three), sum(key(t + T) in Dkeys for t in three)))

print("\nDone in {:.0f} s".format(time.time() - t_start))
