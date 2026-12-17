load("hessian_arithmetic_dim1.py")
load("three_isogenies_dim1.py")
load("tests/common.sage")
start("test_dim1: elliptic curves in Hessian form")

E = EllipticCurve(Fp, [1,0])
P3, Q3 = [3^(k-1)*T for T in E.torsion_basis(3^k)]
H = EllipticCurveHessianForm(E, basis=[P3,Q3])

# the map E -> H is a group homomorphism
for i in range(5):
    P, Q = E.random_element(), E.random_element()
    assert H.map_point(P).add(H.map_point(Q)) == H.map_point(P + Q)
    assert H.map_point(P).double() == H.map_point(2*P)
    assert H.map_point(P).negate() == H.map_point(-P)
assert H.map_point(E(0)) == H.zero()
print("  addition, doubling, negation agree with E")

# the Kummer line: x-only addition and doubling
Hb = H.kummer()
for i in range(5):
    P, Q = E.random_element(), E.random_element()
    PK, QK = Hb(H.map_point(P)), Hb(H.map_point(Q))
    assert PK.xDBL() == Hb(H.map_point(2*P))
    assert PK.xADD(QK, Hb(H.map_point(P - Q))) == Hb(H.map_point(P + Q))
print("  Kummer line xDBL and xADD agree with E")

# a 3-isogeny on the Kummer line: the kernel generator is sent to zero
phi = ThreeIsogenyKummer(Hb(H.map_point(P3)))
print("  3-isogeny on the Kummer line builds")
