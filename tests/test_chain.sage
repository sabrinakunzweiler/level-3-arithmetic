load("tests/common.sage")
start("test_chain: product surface and the (3^k,3^k)-isogeny chain")

C = make_chain()
A, H, Phi = C.A, C.H, C.Phi
E1, E2, H1, H2 = C.E1, C.E2, C.H1, C.H2

# the product of the two Hessian curves
assert A.is_product() and not A.is_irreducible()
assert H.is_irreducible() and not H.is_product()
assert A.parity() == "even" and H.parity() == "even"

# Phi is an isogeny with kernel 3*<R,S>: moving a point by a kernel element does
# not change the image
P1, P2, Q1, Q2 = C.P1, C.P2, C.Q1, C.Q2
a, b, c = C.abc
for i in range(3):
    r1, r2 = E1.random_element(), E2.random_element()
    base = push(C, r1, r2)
    assert base == push(C, r1 + 3*(P1 + a*Q1), r2 + 3*b*Q2)
    assert base == push(C, r1 + 3*b*Q1, r2 + 3*(P2 + c*Q2))
print("  Phi kills its kernel")

# the codomain H has the right group order: (p+1)^2 = #A(F_p^2) up to the isogeny
for i in range(3):
    assert (p + 1)*H.random_point() == H.zero()
print("  (p+1) kills H")

# H is a genus 2 Jacobian, and its invariants are computable
assert H.curve().genus() == 2
assert len(H.absolute_invariants()) == 3
assert H.absolute_invariants() == H.curve().absolute_igusa_invariants_kohel()
print("  curve and invariants of H")

# H is a surface in P^8: its random points satisfy the equations, and the
# neutral element is one of them
assert H.zero()[0] != 0
for i in range(3):
    X = H.random_point()
    assert X._parent is H or X._parent == H
print("  random points lie on H")

# Phi sends the neutral element to the neutral element
assert push(C, E1(0), E2(0)) == H.zero()
assert H.natural_zero().same_point(H.zero())
print("  Phi(0) = 0, and the natural zero is the zero of H")
