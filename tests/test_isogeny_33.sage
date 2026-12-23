"""
(3,3)-isogenies H.isogeny([K1, K2]): kernels <P1 + a Q1 + b Q2, P2 + b Q1 + c Q2> in the canonical basis of H[3].
There is no independent ground truth for the codomain here, so we check the isogeny itself: the kernel is exactly
<K1, K2>, f is a homomorphism, e_n(f x, f y) = e_n(x, y)^3, and the refused kernels.
"""
load("tests/common.sage")
start("test_isogeny_33")

C = make_chain()
H = C.H
P1, P2, Q1, Q2 = H.canonical_basis()

# p + 1 = 8*3^k: 4-torsion points of H, from the 4-torsion of E1 x E2
cof = (p + 1) // 4
def point4():
    return push(C, cof * C.E1.random_element(), cof * C.E2.random_element())

three_torsion = [i*P1 + j*P2 + k_*Q1 + l*Q2 for i in range(3) for j in range(3) for k_ in range(3) for l in range(3)]

for (a, b, c) in [(0, 0, 0), (1, 0, 0), (0, 1, 2), (2, 1, 1)]:
    K1 = P1 + a*Q1 + b*Q2
    K2 = P2 + b*Q1 + c*Q2
    kernel = [i*K1 + j*K2 for i in range(3) for j in range(3)]

    # the generators given in another form: <K1 + K2, 2*K1> is the same group
    for gens in ([K1, K2], [K1 + K2, 2*K1]):
        phi = H.isogeny(gens)
        Z = phi.codomain().zero()
        assert phi.degree() == 9 and len(phi.kernel()) == 8

        # the kernel is exactly <K1, K2>
        assert all(phi(K).same_point(Z) for K in kernel)
        assert sum(1 for T in three_torsion if phi(T).same_point(Z)) == 9
        assert phi(H.zero()).same_point(Z)

        # homomorphism
        X, Y = H.random_point(), H.random_point()
        assert phi(X + Y) == phi(X) + phi(Y)

    # e_4(f x, f y) = e_4(x, y)^3
    for _ in range(50):
        X, Y = point4(), point4()
        if X.weil_pairing(Y, 4) != 1:
            break
    assert X.weil_pairing(Y, 4) != 1
    assert phi(X).weil_pairing(phi(Y), 4) == X.weil_pairing(Y, 4)^3

    print((a, b, c), "ok")

# refused kernels: not isotropic; a kernel that meets <Q1, Q2> (not implemented yet)
try:
    H.isogeny([P1, Q1])
    raise AssertionError("a kernel that is not isotropic was accepted")
except ValueError:
    pass
for bad in ([Q1, Q2], [Q1, P2], [P1 + Q1, Q2]):
    try:
        H.isogeny(bad)
        raise AssertionError("a kernel that meets <Q1, Q2> was accepted")
    except NotImplementedError:
        pass
print("OK")
