load("tests/common.sage")
start("test_addition: the group law of the even model")

C = make_chain()
H, A = C.H, C.A
E1, E2, H1, H2 = C.E1, C.E2, C.H1, C.H2
Z = H.zero()

# group axioms
for i in range(3):
    P, Q, S = H.random_point(), H.random_point(), H.random_point()
    assert P + Q == Q + P
    assert (P + Q) + S == P + (Q + S)
    assert P + Z == P and Z + P == P
    assert P + (-P) == Z
    assert (P + Q) - Q == P
    assert P + P == 2*P
    assert 5*P == P + P + P + P + P
    assert (p + 1)*P == Z
print("  commutative, associative, identity, inverses, multiples")

# ground truth from E1 x E2: Phi is a homomorphism
for i in range(3):
    r1, r2 = E1.random_element(), E2.random_element()
    s1, s2 = E1.random_element(), E2.random_element()
    assert push(C, r1, r2) + push(C, s1, s2) == push(C, r1 + s1, r2 + s2)
    assert 2*push(C, r1, r2) == push(C, 2*r1, 2*r2)
print("  addition and doubling agree with E1 x E2")

# the product surface has its own addition formula
for i in range(3):
    r1, r2 = E1.random_element(), E2.random_element()
    s1, s2 = E1.random_element(), E2.random_element()
    X, Y = A([H2(r2), H1(r1)]), A([H2(s2), H1(s1)])
    assert X + Y == A([H2(r2 + s2), H1(r1 + s1)])
print("  addition on the product surface")

# the 16 two-torsion points: all killed by 2, and (T + T) is the zero
evens, odds = H.even_two_torsion_points(), H.odd_two_torsion_points()
for T in evens + odds:
    T = H(T._coords)
    assert T + T == Z
print("  two-torsion points are killed by 2")

# the edge case F(P,Q) = 0: for Q = P + T with T odd two-torsion, the first
# coordinate of P - Q vanishes, so the formula needs a 3-torsion translation
T = H(odds[0]._coords)
for i in range(3):
    P = H.random_point()
    Q = P + T
    assert P + Q == (P + P) + T
    assert Q + P == (P + P) + T
print("  addition of P and P + T (F = 0 edge case)")
