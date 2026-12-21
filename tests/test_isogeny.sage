load("tests/common.sage")
start("test_isogeny: (2,2)-isogenies H.isogeny(kernel)")

H = make_chain().H
Z = H.zero()
evens = H.even_two_torsion_points()
odds = H.odd_two_torsion_points()
H2 = [H(P._coords) for P in evens + odds]            # all of H[2]: 10 + 6 points
assert len(H2) == 16
nonzero = [P for P in H2 if not P.same_point(Z)]


def key(P):
    return tuple(P.normalize()._coords)


# the 15 maximal isotropic subgroups of H[2]: {A, B, A + B} with e_2(A, B) = 1
kernels = {}
for i, A in enumerate(nonzero):
    for B in nonzero[i+1:]:
        if A.weil_pairing(B, 2) == 1:
            kernels[frozenset([key(A), key(B), key(A + B)])] = (A, B)
assert len(kernels) == 15
print("  H[2] has 15 maximal isotropic subgroups")

# --- every kernel gives an isogeny, whose kernel is exactly the given group
# (except a kernel with a codomain that is a product of elliptic curves, for a special H)
invariants, isogenies, skipped = [], [], 0
for (A, B) in kernels.values():
    try:
        phi = H.isogeny([A, B])
    except NotImplementedError as e:
        assert "product" in str(e)
        skipped += 1
        continue
    isogenies.append(phi)
    C = phi.codomain()
    assert phi.domain() is H and phi.degree() == 4
    assert {key(K) for K in phi.kernel()} == {key(A), key(B), key(A + B)}

    # a homomorphism (H, 0) -> (C, phi(0)), with phi(0) the neutral element of C
    assert phi(Z) == C.zero()
    X, Y = H.random_point(), H.random_point()
    assert phi(X + Y) == phi(X) + phi(Y)

    # its kernel in H[2] is exactly {0, A, B, A + B}
    images = [phi(P) for P in H2]
    zeros = {key(P) for P, Q in zip(H2, images) if Q.is_zero()}
    assert zeros == {key(Z), key(A), key(B), key(A + B)}
    # and two-torsion goes to two-torsion
    assert all((Q + Q).is_zero() for Q in images)

    # the natural zero is mapped to the natural zero
    assert C.natural_zero().same_point(phi(H.natural_zero()))
    invariants.append(C.absolute_invariants())
assert len(isogenies) >= 10
print("  {} kernels: homomorphisms with exactly this kernel, {} different codomains ({} skipped)".format(
    len(isogenies), len(set(invariants)), skipped))

# --- the Weil pairing: e_n(f x, f y) = e_n(x, y)^2 for odd n, here n = 3
n = 3
cof = (p + 1) // n
for phi in isogenies[:3]:
    for i in range(2):
        e = 1
        while e == 1:                                # a random pair is isotropic with probability 1/3
            X, Y = cof * H.random_point(), cof * H.random_point()
            e = X.weil_pairing(Y, n)
        assert phi(X).weil_pairing(phi(Y), n) == e**2
print("  e_3(f x, f y) = e_3(x, y)^2")

# --- composition: the generic composite of morphisms
phi = isogenies[0]
neg = phi.codomain().negation()
comp = neg * phi
P = H.random_point()
assert comp.domain() is H and comp(P) == neg(phi(P))
print("  composition")

# --- the kernels that are not implemented, or not allowed
def raises(error, kernel, dom=H):
    try:
        dom.isogeny(kernel)
    except error:
        return True
    return False

A, B = list(kernels.values())[0]
Q = next(P for P in nonzero if P.weil_pairing(A, 2) != 1)
assert raises(ValueError, [A, Q])                    # not isotropic
assert raises(NotImplementedError, [A])              # order 2 subgroup
assert raises(NotImplementedError, [A, A])
assert raises(NotImplementedError, [A, Z])
assert raises(NotImplementedError, [A, B, A + B])
assert raises(NotImplementedError, [A, 3 * H.random_point()])   # not two-torsion
print("  bad kernels are refused")

# --- the odd model D of the same surface (neutral element the odd point T).
# tau : (H, 0) -> (D, T), g -> g + T is an isomorphism of groups, so the isogeny
# on D with kernel tau(ker) is the same isogeny, in another model.
T = odds[0]
D = H.to_odd(T)
tau = lambda g: D((g + T)._coords)
for phi in isogenies[:3]:
    A, B = phi.kernel()[:2]
    psi = D.isogeny([tau(A), tau(B)])
    assert psi.codomain().absolute_invariants() == phi.codomain().absolute_invariants()
    assert psi(D.zero()) == psi.codomain().zero()
    X, Y = D.random_point(), D.random_point()
    assert psi(X + Y) == psi(X) + psi(Y)
    # the same pairings on the same (group elements of) 3-torsion points
    e = 1
    while e == 1:
        X, Y = cof * H.random_point(), cof * H.random_point()
        e = X.weil_pairing(Y, n)
    assert psi(tau(X)).weil_pairing(psi(tau(Y)), n) == phi(X).weil_pairing(phi(Y), n)
print("  odd model: same codomain and pairings as the even model")
print("test_isogeny passed")
