"""
Composite (N,N)-isogenies H.isogeny([K1, K2]), N = 6, 9, 12, 18, 27: only 2 and 3 are available on this field
(p + 1 = 8*3^k); the prime 5 is in test_isogeny_55.sage (N = 10, 15).

The steps are the prime isogenies, all (3,3) first and then the others. There is no independent ground truth for
the codomain here, so we check the isogeny itself: the order of the steps, the kernel, a homomorphism and
e_4(f x, f y) = e_4(x, y)^N for odd N.
"""
load("tests/common.sage")
start("test_isogeny_composite")

C = make_chain()
H = C.H
Z = H.zero()
P1, P2, Q1, Q2 = H.canonical_basis()


def key(P):
    return tuple(P.normalize()._coords)


def isotropic_pair(n):
    """ random K1, K2 of order n with e_n(K1, K2) = 1, in H[n] (n | p + 1) """
    cof = (p + 1) // n
    while True:
        K1, K2 = cof * H.random_point(), cof * H.random_point()
        if K1.order() == n and K2.order() == n and K1.weil_pairing(K2, n) == 1:
            return K1, K2


def isogeny_of(gens):
    """ H.isogeny(gens), or None if a prime step is not implemented (a (3,3)-kernel that meets <Q1, Q2>, ...) """
    try:
        return H.isogeny(gens)
    except NotImplementedError as e:
        print("    (not implemented: {})".format(str(e)[:60]))
        return None


def check(phi, N, gens, ells):
    """ the steps, the kernel, a homomorphism, and e_4(f x, f y) = e_4(x, y)^N for N odd """
    K1, K2 = gens
    assert phi.domain() is H and phi.degree() == N^2
    assert [s._ell for s in phi.prime_steps()] == ells
    Zc = phi.codomain().zero()
    assert phi(K1).same_point(Zc) and phi(K2).same_point(Zc)
    for _ in range(5):
        i, j = ZZ.random_element(N), ZZ.random_element(N)
        assert phi(i*K1 + j*K2).same_point(Zc)
    X, Y = H.random_point(), H.random_point()
    assert not phi(X).same_point(Zc)
    assert phi(X + Y) == phi(X) + phi(Y)
    if N % 2 == 1:
        cof = (p + 1) // 4
        for _ in range(50):
            U = push(C, cof * C.E1.random_element(), cof * C.E2.random_element())
            V = push(C, cof * C.E1.random_element(), cof * C.E2.random_element())
            if U.weil_pairing(V, 4) != 1:
                break
        assert U.weil_pairing(V, 4) != 1
        assert phi(U).weil_pairing(phi(V), 4) == U.weil_pairing(V, 4)^N


# the 15 maximal isotropic subgroups of H[2]
H2 = [H(P._coords) for P in H.even_two_torsion_points() + H.odd_two_torsion_points()]
nonzero = [P for P in H2 if not P.same_point(Z)]
kers2 = {}
for i, A in enumerate(nonzero):
    for B in nonzero[i+1:]:
        if A.weil_pairing(B, 2) == 1:
            kers2[frozenset([key(A), key(B), key(A + B)])] = (A, B)
kers2 = list(kers2.values())


# ---- N = 6: a 2-part and a 3-part <P1 + a Q1 + b Q2, P2 + b Q1 + c Q2>
for (a, b, c) in [(0, 0, 0), (1, 2, 1), (2, 1, 0)]:
    A, B = kers2[ZZ.random_element(len(kers2))]
    gens = [A + P1 + a*Q1 + b*Q2, B + P2 + b*Q1 + c*Q2]
    phi = isogeny_of(gens)
    if phi is not None:
        check(phi, 6, gens, [3, 2])
print("N = 6")

# ---- N = 9, 27, 12, 18: random isotropic kernels (some are not implemented yet, then try another)
for N, ells in [(9, [3, 3]), (27, [3, 3, 3]), (12, [3, 2, 2]), (18, [3, 3, 2])]:
    for attempt in range(12):
        if N % 2 == 0:
            # a 2-part and a 3-part: e_N(K1, K2) is the product of the pairings of the parts
            n2 = 2^valuation(N, 2)
            (A, B), (C1, C2) = isotropic_pair(n2), isotropic_pair(N // n2)
            gens = [A + C1, B + C2]
        else:
            gens = list(isotropic_pair(N))
        phi = isogeny_of(gens)
        if phi is not None:
            check(phi, N, gens, ells)
            break
    else:
        raise AssertionError("no implemented kernel of order {} found".format(N))
    print("N =", N)


# ---- refused kernels
A0, B0 = kers2[0]
try:
    H.isogeny([A0 + P1, B0 + Q1])        # e_3(P1, Q1) != 1: not isotropic
    raise AssertionError("a kernel that is not isotropic was accepted")
except ValueError:
    pass
K1, K2 = isotropic_pair(9)
for bad in ([K1, 3*K2], [K1], [Z, Z]):  # different orders, one generator, trivial
    try:
        H.isogeny(bad)
        raise AssertionError("a bad kernel was accepted")
    except NotImplementedError:
        pass
print("OK")
