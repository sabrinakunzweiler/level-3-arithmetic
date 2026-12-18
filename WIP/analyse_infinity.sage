"""
WIP: does ∞ = {X00 = 0} have arithmetic properties, or is it just a geometric set?

Loads the saved points (WIP/loaded_infinity.sage, from WIP/infinity_p53_k3_seed0.json: 3060 points on a surface
with H(F_q) = (Z/54)^4) and measures how ∞ sits in the group. A random subset of that size would look uniform
in every test below.

  1. the 2-part of the points: 27*P is a point of H[2], so ∞ is divided into 16 classes
  2. the orders of the points (2-part and 3-part), against a random point of (Z/54)^4
  3. closure: how often P + Q and P - Q are on ∞ again, for P, Q on ∞
  4. translates: |∞ ∩ (∞ + t)| for the 16 two-torsion points t, and for some three-torsion points t
     (these are the coordinate hyperplane sections X_ij = 0, which meet ∞ in at most 18 points)
  5. the sum of the 18 points of ∞ ∩ {X_ij = 0}: ∞ is a curve on the abelian surface, so linearly equivalent
     divisors on it have the same sum. All hyperplane sections are linearly equivalent, so this sum is the same
     constant for every hyperplane (when the 18 points are all rational).

Run from the repo root:   PYTHONPATH=. sage -c "load('WIP/analyse_infinity.sage')"
"""
import random
import time
from collections import Counter

load("WIP/loaded_infinity.sage")

random.seed(int(0))
q = p^2
Z = H.zero()
N_EXP = p + 1            # the exponent of H(F_q): H(F_q) = (Z/(p+1))^4 for the supersingular surface
t_start = time.time()


def key(P):
    c = P._coords
    i = next(i for i in range(9) if c[i] != 0)
    return tuple(v/c[i] for v in c)


Dkeys = {key(P) for P in D}
two_torsion = evens + odds
names = {}
for i, S in enumerate(evens):
    names[key(S)] = "zero" if key(S) == key(Z) else "even{}".format(i)
for i, T in enumerate(odds):
    names[key(T)] = "odd{}".format(i)

print("\n|∞| = {}, q = {}, group (Z/{})^4 of {} elements".format(len(D), q, N_EXP, N_EXP^4))
assert all(key(-P) in Dkeys for P in D)
print("two-torsion points on ∞:", sorted(names[key(S)] for S in two_torsion if key(S) in Dkeys))


# ----------------------------------------------------------------- 1. the 2-part
print("\n1. the 2-part of the points of ∞  (27*P in H[2])", flush=True)
assert N_EXP == 54
two_part = {}
for P in D:
    two_part[key(P)] = names[key(27*P)]
count = Counter(two_part.values())
print("   ", dict(sorted(count.items())))
print("    a random subset would give about {:.0f} per class".format(float(len(D)/16)))


# ----------------------------------------------------------------- 2. orders
print("\n2. orders (2-part, 3-part)", flush=True)


def three_part_order(P):
    Q = 2*P                         # kills the 2-part, keeps the 3-part (of order dividing 27)
    if key(Q) == key(Z):
        return 1
    Q3 = 3*Q
    if key(Q3) == key(Z):
        return 3
    Q9 = 3*Q3
    return 9 if key(Q9) == key(Z) else 27


orders3 = Counter(three_part_order(P) for P in D)
orders2 = Counter(1 if two_part[key(P)] == "zero" else 2 for P in D)
exp3 = {1: 1, 3: 3^4 - 1, 9: 9^4 - 3^4, 27: 27^4 - 9^4}
print("    3-part order  observed / expected for a random subset of the same size:")
for o in (1, 3, 9, 27):
    print("      {:>2}: {:>5} / {:.1f}".format(o, orders3[o], float(len(D) * exp3[o] / 27^4)))
print("    2-part trivial (27P = 0) / order 2:  {} / {}   (expected {:.1f} / {:.1f})".format(
    orders2[1], orders2[2], float(len(D)/16), float(len(D)*15/16)))


# ----------------------------------------------------------------- 3. closure
print("\n3. closure under the group law (random pairs of points of ∞)", flush=True)
M = 1500
pairs = [(random.randrange(len(D)), random.randrange(len(D))) for i in range(M)]
sums = sum(1 for (i, j) in pairs if i != j and (D[i] + D[j])._coords[0] == 0)
diffs = sum(1 for (i, j) in pairs if i != j and (D[i] - D[j])._coords[0] == 0)
print("    P + Q on ∞: {} of {};  P - Q on ∞: {} of {}   (a random point is on ∞ with probability {:.1e}, "
      "so we expect {:.2f})".format(sums, M, diffs, M, float(len(D)/N_EXP^4), float(M*len(D)/N_EXP^4)))


# ----------------------------------------------------------------- 4. translates
print("\n4. |∞ ∩ (∞ + t)|", flush=True)
for S in two_torsion:
    if key(S) == key(Z):
        continue
    n = sum(1 for P in D if (P + S)._coords[0] == 0)
    print("    t = {:<6} (two-torsion): {}".format(names[key(S)], n), flush=True)

three = []
while len(three) < 6:
    Q = (N_EXP//3) * H.random_point()
    if key(Q) != key(Z) and key(Q) not in {key(t) for t in three}:
        three.append(Q)
print("    three-torsion points t:")
for t in three:
    zero_coords = None
    shifted = [P + t for P in D]
    common = [j for j in range(9) if all(X._coords[j] == 0 for X in shifted)]
    n = sum(1 for X in shifted if X._coords[0] == 0)
    print("      |∞ ∩ (∞ + t)| = {:>2}, and ∞ + t = {{X_{} = 0}}".format(
        n, ["00", "01", "02", "10", "11", "12", "20", "21", "22"][common[0]] if common else "?"), flush=True)


# ----------------------------------------------------------------- 5. sums over hyperplane sections
print("\n5. the sum of the points of ∞ ∩ {X_j = 0}, for the coordinate hyperplanes", flush=True)
coordnames = ["00", "01", "02", "10", "11", "12", "20", "21", "22"]
sums_by_j = {}
for j in range(1, 9):
    pts = [P for P in D if P._coords[j] == 0]
    line = "    X_{}: {} rational points".format(coordnames[j], len(pts))
    if len(pts) == 18:
        S = pts[0]
        for P in pts[1:]:
            S = S + P
        sums_by_j[j] = S
        line += ", sum = {}".format(names.get(key(S), "not two-torsion"))
    print(line, flush=True)
if sums_by_j:
    vals = {key(S) for S in sums_by_j.values()}
    print("    the sum is the same for the {} hyperplanes with 18 rational points: {}".format(
        len(sums_by_j), len(vals) == 1))

print("\nDone in {:.0f} s".format(time.time() - t_start))
