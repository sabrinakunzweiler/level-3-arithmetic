load("tests/common.sage")
start("test_pairings: Tate and Weil pairings")

C = make_chain()
H, A = C.H, C.A
E1, E2, H1, H2 = C.E1, C.E2, C.H1, C.H2
N = p + 1

# on the product, the pairing is the product of the pairings of Sage
for n in [2, 3, 4, 8]:
    for i in range(3):
        X2, X1 = (N//n)*E2.random_element(), (N//n)*E1.random_element()
        Y2, Y1 = (N//n)*E2.random_element(), (N//n)*E1.random_element()
        X = A([H2(X2), H1(X1)])
        Y = A([H2(Y2), H1(Y1)])
        assert X.weil_pairing(Y, n) == X2.weil_pairing(Y2, n) * X1.weil_pairing(Y1, n)
print("  Weil pairing on the product agrees with Sage")

# bilinear, alternating, of order dividing n, on H itself
for n in [2, 4, 8]:
    for i in range(3):
        P = (N//n)*H.random_point()
        Q = (N//n)*H.random_point()
        e = P.weil_pairing(Q, n)
        assert e^n == 1
        assert P.weil_pairing(P, n) == 1
        assert Q.weil_pairing(P, n) == e^(-1)
        assert (2*P).weil_pairing(Q, n) == e^2
        assert P.weil_pairing(2*Q, n) == e^2
print("  Weil pairing on H is bilinear, alternating, of order n")

# a pairing which is nontrivial: a symplectic 2-power basis from E1 x E2
# (Phi^dual o Phi = [3^(k-1)], so e_H(Phi X, Phi Y) = e_A(X, Y)^(3^(k-1)))
for n in [2, 4]:
    U1, U2 = E2.torsion_basis(n)
    V1, V2 = E1.torsion_basis(n)
    basis_A = [A([H2(U1), H1(E1(0))]), A([H2(U2), H1(E1(0))]),
               A([H2(E2(0)), H1(V1)]), A([H2(E2(0)), H1(V2)])]
    basis_H = [C.Phi(T) for T in basis_A]
    nontrivial = False
    for i in range(4):
        for j in range(4):
            eA = basis_A[i].weil_pairing(basis_A[j], n)
            eH = basis_H[i].weil_pairing(basis_H[j], n)
            assert eH == eA^(3^(k-1))
            nontrivial = nontrivial or eH != 1
    assert nontrivial
print("  Weil pairing compatible with the isogeny, nontrivial values")

# the canonical 3-torsion basis of H is symplectic
P1, P2, Q1, Q2 = H.canonical_basis()
assert P1.weil_pairing(Q1, 3) == om^2
assert P2.weil_pairing(Q2, 3) == om^2
assert P1.weil_pairing(Q2, 3) == 1 and P2.weil_pairing(Q1, 3) == 1
assert P1.weil_pairing(P2, 3) == 1 and Q1.weil_pairing(Q2, 3) == 1
print("  canonical 3-torsion basis is symplectic")

# Tate pairing: trivial on the F_p^2-rational points, where p + 1 = 8*3^k
basis3 = [P1, P2, Q1, Q2]
for T in basis3:
    assert T.tate_profile(basis3, 3) == [1, 1, 1, 1]
print("  Tate profiles of the 3-torsion basis are trivial")
