load("tests/common.sage")
from hessian_morphisms_dim2 import AbelianSurfaceHessianTranslation as Translation
start("test_translation: translations by two-torsion points (changes of model)")

H = make_chain().H
Z = H.zero()
evens = [S for S in H.even_two_torsion_points() if not S.same_point(Z)]
odds = H.odd_two_torsion_points()
S1, S2, T1, T2 = evens[0], evens[1], odds[0], odds[1]
pts = [Z, S1, S2, T1, T2, S1 + T1] + [H.random_point() for i in range(3)]


def same_model(A, B):
    return A == B and B == A


# the constructor builds a new model and does not touch the domain
for Q, parity in [(S1, "even"), (T1, "odd")]:
    f = Translation(H, Q)
    C = f.codomain()
    assert f.domain() is H and C is not H
    assert H.zero().same_point(Z) and H.parity() == "even"
    assert C.parity() == parity and C.zero().same_point(Q)
    assert C._d == H._d and C._h == H._h
    assert C.natural_zero().same_point(H.natural_zero())
    assert f.translation_point().same_point(Q)
    assert "Translation by" in repr(f)
    # it is the model that to_even / to_odd give
    model = H.to_even(S1) if parity == "even" else H.to_odd(T1)
    Φ = H.translate_by(Q)
    assert same_model(C, model) and same_model(Φ.codomain(), model)
    assert Φ.domain() is H and Φ.translation_point().same_point(Q)
    assert all(Φ(P) == f(P) for P in pts)
print("  codomain is a new model, the domain is unchanged")

# translation by the neutral element is the identity model
f = Translation(H, Z)
assert f.codomain() is H and all(f(P) == P for P in pts)
print("  translation by zero")

# P |-> P + Q, sends the neutral element to Q, is a group isomorphism
for Q in (S1, S2, T1, T2):
    f = Translation(H, Q)
    C = f.codomain()
    assert f(Z).same_point(Q) and f(Z) == C.zero()
    for P in pts:
        assert f(P)._parent is C
        assert f(P).same_point(P + Q)
        for R in pts[:6]:
            assert f(P + R) == f(P) + f(R)
    # injective on our sample
    assert len(set(tuple(f(P)._coords) for P in pts[:6])) == 6
print("  P -> P + Q is an isomorphism sending zero to Q (even and odd Q)")

# inverse
for Q in (S1, T1):
    f = Translation(H, Q)
    g = f.inverse()
    assert same_model(g.codomain(), H) and g.domain() is f.codomain()
    for P in pts:
        assert g(f(P)) == P
        assert f(g(f(P))) == f(P)
    assert all((g * f)(P) == P for P in pts)
print("  inverse")

# composition: f2 o f1 is the translation by the coordinates of the point of f2
for Q1, Q2 in [(S1, S2), (S1, T1), (T1, S1), (T1, T2), (T1, Z), (S1, Z)]:
    f1 = Translation(H, Q1)
    f2 = Translation(f1.codomain(), f1.codomain()(Q2._coords))
    g = f2 * f1
    assert g.domain() is H and same_model(g.codomain(), f2.codomain())
    assert g.translation_point().same_point(Q2)
    assert all(g(P) == f2(f1(P)) for P in pts)
print("  composition (even/odd, all parities)")

# starting from an odd model
O = H.to_odd(T1)
for Q in (S1, T2):
    f = Translation(O, Q)
    assert f.domain() is O and f.codomain().zero().same_point(Q)
    assert f.codomain().parity() == ("odd" if Q[0] == 0 else "even")
    for P in pts:
        P = O(P._coords)
        assert f(P).same_point(P + O(Q._coords))
        assert f.inverse()(f(P)) == P
assert same_model(Translation(O, T1).codomain(), O)    # translating by its own zero
print("  odd domain")

# things that must be refused
def refused(fn):
    try:
        fn()
    except AssertionError:
        return True
    return False

P = H.random_point()
while (P + P).same_point(Z):
    P = H.random_point()
assert refused(lambda: Translation(H, P)), "a point that is not two-torsion"
f = Translation(H, S1)
assert refused(lambda: f(f.codomain().zero())), "a point of the codomain is not a point of the domain"
assert refused(lambda: (f * f)), "composition needs codomain == domain"
try:
    f * 3
    assert False
except NotImplementedError:
    pass
print("  invalid input refused")
