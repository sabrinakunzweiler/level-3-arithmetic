from itertools import product

from isogeny_chain_dim2 import *

k = 4
p = 8*3^k - 1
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
A = R._parent
Phi = compute_isogeny_chain((R,S), (R_9,S_9), k-1, (a,b,c))
H2,H1 = A._elliptic_curves

# the (even) Hessian model of our abelian surface
H = Phi.codomain()
print(H)
print("parity:", H.parity())


# ---------------------------------------------------------------- odd models

# The 16 two-torsion points of H are 10 even (x0 != 0) and 6 odd (x0 = 0).
# Any of them can serve as the neutral element: this changes the group law, not
# the surface. The even ones give the usual law, the odd ones the law
# x (+) y = x + y - T.
evens = H.even_two_torsion_points()
odds = H.odd_two_torsion_points()
print("even two-torsion points:", len(evens), " odd two-torsion points:", len(odds))

# an odd two-torsion point coming from E1 x E2: (T1, 0) with T1 in E1[2]
TT1 = E1.torsion_basis(2)[0]
T = Phi(A([H2(E2.zero()), H1(TT1)]))
assert T[0] == 0
assert any(T.same_point(S) for S in odds)

# the odd model: same surface, neutral element T. The morphism H -> O, P |-> P + T,
# is H.translate_by(T)
O = H.to_odd(T)
Φ = H.translate_by(T)
assert Φ.codomain() == O and Φ(H.zero()).same_point(T)
print(O)
print("parity:", O.parity())
assert O.zero().same_point(T)
assert O != H     # different neutral element, hence a different model

# every point of the surface is a point of the odd model too, but they are
# different points of different groups, so we convert coordinates explicitly
P = O(H.random_point()._coords)
Q = O(H.random_point()._coords)
Z = O.zero()


# ---------------------------------------------------------------- addition

# the group law of O is x + y - T = x + y + T of H, as T has order two
PQ = P + Q
assert PQ.same_point(H(P._coords) + H(Q._coords) + T)
assert P + Z == P
assert (P + Q) + P == P + (Q + P)
assert P - P == Z
assert (P + P).same_point(2*P)
assert (p+1)*P == Z

# ground truth from E1 x E2: odd points are the image of (R1 + T1, R2), and the
# sum of two of these (which has a T1 too) is the image of (R1 + R1' + T1, R2 + R2')
def random_odd_point():
    r1, r2 = E1.random_element(), E2.random_element()
    return r1, r2, Phi(A([H2(r2), H1(r1 + TT1)]))

r1, r2, X = random_odd_point()
s1, s2, Y = random_odd_point()
XY = Phi(A([H2(r2 + s2), H1(r1 + s1 + TT1)]))
assert (O(X._coords) + O(Y._coords)).same_point(XY)
print("addition works")

# doubling is fine too, even though the cubical doubling of an odd model always
# needs a 3-torsion translation (s vanishes at the neutral element)
assert (O(X._coords) + O(X._coords)).same_point(O(X._coords).cubical_dbl())
print("doubling works")


# ---------------------------------------------------------------- cubical arithmetic

# the cubical arithmetic is rederived for the odd model, depends on the s-form; the lifts of
# multiples agree no matter how we compute them
X = O(H.random_point()._coords)
X2 = X.cubical_dbl()
X3 = X2.cubical_add(X, X)
assert X2.cubical_dbl()._coords == X3.cubical_add(X, X2)._coords
assert X3.cubical_add(X2, X)._coords == X2.cubical_dbl().cubical_add(X, X3)._coords
assert X.cubical_add(Z, X).get_ratio(X) == 1      # X (+) T = X, also for lifts
print("cubical arithmetic works")


# ---------------------------------------------------------------- pairings

# the odd model computes Tate and Weil pairings with the same overall structure code,
# and they agree with the ones of the even model
N = p + 1
for n in [2, 4, 8]:
    for i in range(2):
        P0 = (N // n)*H.random_point()
        Q0 = (N // n)*H.random_point()
        P0o = O((P0 + T)._coords)       # the point P0 (as a group element) in O
        Q0o = O((Q0 + T)._coords)
        assert P0o.weil_pairing(Q0o, n) == P0.weil_pairing(Q0, n)
        assert P0o.reduced_tate_pairing(Q0o, n) == P0.reduced_tate_pairing(Q0, n)
print("Tate and Weil pairings of the odd model agree with the even model")


# ---------------------------------------------------------------- back to even

# H remembers where it came from: its "natural" neutral element
# which it derived from the natural neutral element of the product
print("natural zero is the neutral element of H:", H.natural_zero().same_point(H.zero()))
assert O.natural_zero().same_point(H.natural_zero())

# back to the original even model (this returns H itself); the morphism O -> H is
# the translation by the natural zero
assert O.to_even() is H
Ψ = O.translate_by(H.natural_zero())
assert Ψ.codomain() is H

# any even two-torsion point is a possible neutral element too, and so is any
# odd one, from any model. The natural zero stays the same throughout.
S = [S for S in evens if not S.same_point(H.zero())][0]
H_S = H.to_even(S)
assert H_S.parity() == "even" and H_S != H
assert H_S.natural_zero().same_point(H.natural_zero())

T2 = [T2 for T2 in odds if not T2.same_point(T)][0]
O2 = O.to_odd(T2)
assert O2.parity() == "odd" and O2 != O
assert O2.to_even() is H
print("moving between models works")
