load("tests/common.sage")
start("test_odd_model: odd models, and moving between models")

C = make_chain()
H = C.H
Z = H.zero()
N = p + 1

# 16 two-torsion points: 10 even, 6 odd, all fixed by negation
evens, odds = H.even_two_torsion_points(), H.odd_two_torsion_points()
assert len(evens) == 10 and len(odds) == 6
assert all(S[0] != 0 for S in evens) and all(T[0] == 0 for T in odds)
assert any(S.same_point(Z) for S in evens)
for S in evens + odds:
    assert S.negate().same_point(S)
print("  10 even and 6 odd two-torsion points")

# an odd model: same surface, neutral element T
T = H(odds[0]._coords)
O = H.to_odd(T)
Φ = H.translate_by(T)
assert Φ.domain() is H and Φ.codomain() == O
assert O.parity() == "odd" and H.parity() == "even"
assert "Odd" in repr(O) and "Even" in repr(H)
assert O.zero().same_point(T)
assert O._d == H._d and O._h == H._h
# models with a different neutral element are different
assert O != H and H == H and H.to_even(H(evens[1]._coords)) != H
assert hash(O) == hash(O)
print("  to_odd, parity, repr, equality")

# the odd law is the even law shifted by T: x (+) y = x + y - T = x + y + T
Zo = O.zero()
for i in range(3):
    P, Q, S = [O(H.random_point()._coords) for j in range(3)]
    assert (P + Q).same_point(H(P._coords) + H(Q._coords) + T)
    assert P + Q == Q + P
    assert (P + Q) + S == P + (Q + S)
    assert P + Zo == P
    assert P + (-P) == Zo
    assert P + P == 2*P and (P + P).same_point(P.cubical_dbl())
    assert (p + 1)*P == Zo
print("  odd law is a group law, equal to the even law shifted by T")

# the points of different models are different points
P = H.random_point()
try:
    P + O(P._coords)
    raise RuntimeError("adding points of different models should fail")
except RuntimeError:
    raise
except Exception:
    pass
print("  points of different models cannot be added")

# addition matrix is antisymmetric, and the hardcoded s agrees with the fitted s
M = O.addition_matrix()
assert M == -M.transpose() and all(M[i,i] == 0 for i in range(4))
for Ti in odds:
    Oi = H.to_odd(H(Ti._coords))
    form = Oi._cubical_s_form()
    assert form[0] == Oi._s_coefficient() and all(v == 0 for v in list(form)[1:])
print("  s-coefficient of all six odd models agrees with the fitted s-form")

# cubical arithmetic: consistent lifts; s vanishes at 0~ so doubling translates
X = O(H.random_point()._coords)
X2 = X.cubical_dbl()
X3 = X2.cubical_add(X, X)
assert X2.cubical_dbl()._coords == X3.cubical_add(X, X2)._coords
assert X3.cubical_add(X2, X)._coords == X2.cubical_dbl().cubical_add(X, X3)._coords
assert X.cubical_add(Zo, X).get_ratio(X) == 1
print("  cubical arithmetic is consistent")

# pairings of the odd model are those of the even model
for n in [2, 4, 8]:
    for i in range(2):
        P0, Q0 = (N//n)*H.random_point(), (N//n)*H.random_point()
        P0o, Q0o = O((P0 + T)._coords), O((Q0 + T)._coords)
        assert P0o.weil_pairing(Q0o, n) == P0.weil_pairing(Q0, n)
        assert P0o.reduced_tate_pairing(Q0o, n) == P0.reduced_tate_pairing(Q0, n)
print("  Tate and Weil pairings agree with the even model")

# moving between models; the natural zero never moves
nz = H.natural_zero()
assert O.natural_zero().same_point(nz)
assert O.to_even() is H
Ψ0 = O.translate_by(nz)
assert Ψ0.domain() is O and Ψ0.codomain() is H and Ψ0.translation_point().same_point(nz)
S = H(evens[1]._coords) if not evens[1].same_point(Z) else H(evens[2]._coords)
HS = H.to_even(S)
Ψ = H.translate_by(S)
assert Ψ.domain() is H and Ψ.codomain() == HS and Ψ(Z).same_point(S)
assert HS.parity() == "even" and HS.zero().same_point(S)
assert HS.natural_zero().same_point(nz) and HS.to_even() is not HS
T2 = H(odds[1]._coords)
O2 = O.to_odd(T2)
Φ2 = O.translate_by(T2)
assert Φ2.domain() is O and Φ2.codomain() == O2
assert O2.parity() == "odd" and O2.zero().same_point(T2) and O2 != O
assert O2.natural_zero().same_point(nz) and O2.to_even().zero().same_point(nz)
# the law of HS is the even law shifted by S
P, Q = [HS(H.random_point()._coords) for j in range(2)]
assert (P + Q).same_point(H(P._coords) + H(Q._coords) + S)
print("  to_even, to_odd, natural zero")
