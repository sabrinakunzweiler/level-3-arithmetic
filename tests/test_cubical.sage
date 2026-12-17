load("tests/common.sage")
start("test_cubical: cubical arithmetic on the even model")

C = make_chain()
H = C.H
Z = H.zero()

# cubical arithmetic works on affine lifts, so the lifts of multiples of X must
# be exactly the same no matter how we compute them
for i in range(3):
    X = H.random_point()
    X2 = X.cubical_dbl()
    X3 = X2.cubical_add(X, X)
    X4 = X2.cubical_dbl()
    assert X4._coords == X3.cubical_add(X, X2)._coords
    X5 = X3.cubical_add(X2, X)
    assert X5._coords == X4.cubical_add(X, X3)._coords
    # and the projective point is the one of the group law
    assert X2 == X + X and X3 == 2*X + X and X5 == 5*X
print("  4X and 5X have the same lift whichever way we compute them")

# the ladder computes the same lifts
X = H.random_point()
assert X.cubical_ladder(5)._coords == X.cubical_dbl().cubical_dbl().cubical_add(X, X.cubical_dbl().cubical_add(X, X))._coords
print("  ladder agrees with additions")

# the lifts have the right weights: scaling X by mu scales [2]X~ by mu^4
mu = Fp.random_element()
while mu == 0:
    mu = Fp.random_element()
assert X.scale(mu).cubical_dbl().get_ratio(X.cubical_dbl()) == mu^4
assert X.cubical_add(Z, X).get_ratio(X) == 1      # X~ + 0~ = X~
print("  scaling weights, and X~ + 0~ = X~")

# excellent lifts of two-torsion points: [2]T~ = 0~
for T in H.even_two_torsion_points() + H.odd_two_torsion_points():
    T = H(T._coords)
    L = T.excellent_lift()
    assert L.cubical_dbl()._coords == Z._coords
    assert L == T
print("  excellent lifts of all 16 two-torsion points")

# the s-form: s(X) = c*X00, with c hardcoded in the class and fitted by
# _cubical_s_form from the addition matrix; the two must agree
form = H._cubical_s_form()
c = H._s_coefficient()
assert form[0] == c and all(v == 0 for v in list(form)[1:])
X = H.random_point()
assert H._cubical_s(X) == c*X[0]
print("  hardcoded s-coefficient agrees with the fitted s-form")
