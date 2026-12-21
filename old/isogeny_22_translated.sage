"""
WIP: a (2,2)-isogeny H -> H' between two chain codomains, by moving to an even model.

    E1 x E2 --Phi--> H            Phi: random (3^k,3^k)-chain
       | diag                      |
       v  (phi1 x phi2)            v  Psi : the (2,2)-isogeny we want, ker Psi = Phi(K)
    E3 x E4 --Phi'-> H'           Phi': the (3^k,3^k)-chain on the image basis

phi1 x phi2 is a diagonal (2,2)-isogeny of the products, K = ker(phi1) x ker(phi2).
On H we do not know how to evaluate Psi, but we know the pushforward Phi(K), and:

  1. choose an even two-torsion point T of H such that all of Phi(K) is even in the model H_T
  2. H_T = H.to_even(T), map Phi(K) there (the group element K is the embedded point K + T)
  3. the cubical (2,2)-formula gives the codomain B of H_T -> B (a surface with neutral element
     the image of T). Point evaluation is not implemented, so the image of the natural zero is
     taken from the second chain, as H'.natural_zero()
  4. untranslate: B.to_even(natural zero of H') should be H'

Ground truth for the neutral element of B: H'.to_even(T'), with T' = Phi'(phi1 x phi2 (t)),
where t in (E1 x E2)[2] is the preimage of T under Phi.

Run from the repo root:   PYTHONPATH=. sage -c "load('WIP/isogeny_22_translated.sage')"
(SEED=n for another random surface.) What must hold is asserted; the "hopefully" parts are printed.
"""
load("tests/common.sage")
start("(2,2)-isogeny H -> H' by moving to an even model")


# ----------------------------------------------------------------- (2,2) formula
# (as in Examples/Example_22-isogenies.sage)

def cubical_22_null(ker):
    """ theta null of the codomain, from the kernel {0, K1, K2, K1+K2} of an even model """
    K1 = ker[0].excellent_lift()
    K2 = ker[1].excellent_lift()
    K3 = (K1 + K2).excellent_lift()
    defect = K3.get_ratio(K1.cubical_add(K2, K3))
    assert defect in (1, -1)
    if defect == -1:
        K3 = K3.scale(Fp(-1).sqrt())
    O = K1._parent.zero()
    null = [sum(K[i]^2 for K in [O, K1, K2, K3]) for i in range(9)]
    if all(v == 0 for v in null):    # the sign pattern is not canonical, see the notes
        null = [O[i]^2 - K1[i]^2 - K2[i]^2 + K3[i]^2 for i in range(9)]
    return null


def surface_from_null(coords):
    """ the surface with theta null point `coords` (Decru-Kunzweiler Prop. 3.8, eq. 5), or None """
    t0, t1, t2, t3, t4 = coords[0], coords[1], coords[3], coords[4], coords[5]
    try:
        f = lambda a, b, x, y, z: \
            -(a^3 + 2*b^3 - (x^3 + y^3 + z^3)) / (3*a*b^2 - 3*x*y*z)
        h = tuple(Fp(v) for v in
                  (1, f(t0, t1, t2, t3, t4), f(t0, t2, t1, t3, t4),
                      f(t0, t3, t1, t2, t4), f(t0, t4, t1, t2, t3)))
        x0, x1, x2, x3, x4 = h
        d = (4*x0^3 + x1^3 + x2^3 + x3^3 + x4^3,
             3*(x0*x1^2 + x2*x3*x4), 3*(x0*x2^2 + x1*x3*x4),
             3*(x0*x3^2 + x1*x2*x4), 3*(x0*x4^2 + x1*x2*x3))
        return AbelianSurfaceHessianForm([d, h], omega=omega, OO=list(coords))
    except (ZeroDivisionError, AssertionError, ValueError, TypeError):
        return None


# ----------------------------------------------------------------- the two chains

C = make_chain()                 # E1 x E2 --Phi--> H
H = C.H
a, b, c = C.abc
inv2 = inverse_mod(2, 3^k)
Z = H.zero()


def random_two_torsion(E):
    P, Q = E.torsion_basis(2)
    return [P, Q, P + Q][ZZ.random_element(3)]


def image_chain():
    """
    The diagonal phi1 x phi2 (random 2-isogenies of E1 and E2) and the chain on the images:
    the basis becomes (phi1 P1, phi2 P2, phi1(Q1)/2, phi2(Q2)/2) (the Weil pairing gets squared by
    the degree 2, which the factor 1/2 undoes), and the kernel scalars (2a, 2b, 2c).
    """
    while True:
        try:
            T1, T2 = random_two_torsion(C.E1), random_two_torsion(C.E2)
            phi1, phi2 = C.E1.isogeny(T1), C.E2.isogeny(T2)
            E3, E4 = phi1.codomain(), phi2.codomain()
            basis = (phi1(C.P1), phi2(C.P2), inv2*phi1(C.Q1), inv2*phi2(C.Q2))
            abc2 = (2*a, 2*b, 2*c)
            (R, S), (R_9, S_9) = translate_to_Hessian(basis, k, abc2, E3, E4)
            A2 = R._parent
            Phi2 = compute_isogeny_chain((R, S), (R_9, S_9), k-1, abc2)
            if not Phi2.codomain().is_irreducible():
                continue
        except (ValueError, ZeroDivisionError, ArithmeticError, AssertionError):
            continue
        H4, H3 = A2._elliptic_curves
        return SimpleNamespace(T1=T1, T2=T2, phi1=phi1, phi2=phi2, Phi2=Phi2, H=Phi2.codomain(),
                               A=A2, H3=H3, H4=H4)


D = image_chain()
Hp = D.H                         # H'


def push2(r1, r2):
    """ the image in H' of the point (r1, r2) of E3 x E4 """
    return D.Phi2(D.A([D.H4(r2), D.H3(r1)]))


def psi_on_torsion(t1, t2):
    """ Phi'(phi1 x phi2 (t1, t2)) for a point (t1, t2) of (E1 x E2)[2] """
    return push2(D.phi1(t1), D.phi2(t2))


print("  H  has invariants", H.absolute_invariants())
print("  H' has invariants", Hp.absolute_invariants())


# ----------------------------------------------------------------- two-torsion bookkeeping

E1_2 = [i*P + j*Q for P, Q in [C.E1.torsion_basis(2)] for i in range(2) for j in range(2)]
E2_2 = [i*P + j*Q for P, Q in [C.E2.torsion_basis(2)] for i in range(2) for j in range(2)]
pairs = [(t1, t2) for t1 in E1_2 for t2 in E2_2]         # the 16 points of (E1 x E2)[2]
on_H = [push(C, t1, t2) for (t1, t2) in pairs]            # their images in H[2]
on_Hp = [psi_on_torsion(t1, t2) for (t1, t2) in pairs]    # their images in H'[2]
for i in range(16):
    for j in range(i):
        assert not on_H[i].same_point(on_H[j])


def preimage_index(T):
    """ the index of the t in (E1 x E2)[2] with Phi(t) = T """
    return [i for i in range(16) if on_H[i].same_point(T)][0]


# the kernel K = <(T1, 0), (0, T2)> of phi1 x phi2, and its pushforward to H
K1 = push(C, D.T1, C.E2(0))
K2 = push(C, C.E1(0), D.T2)
K12 = K1 + K2
for K in (K1, K2, K12):
    assert K + K == Z and not K.same_point(Z)          # three nonzero two-torsion points
# they are killed by Psi: their images in H' are the zero of H'
for (t1, t2) in [(D.T1, C.E2(0)), (C.E1(0), D.T2)]:
    assert psi_on_torsion(t1, t2).same_point(Hp.natural_zero())
print("  the pushforward of K has", [("odd" if X[0] == 0 else "even") for X in (K1, K2, K12)],
      "points in the natural model")


# ----------------------------------------------------------------- move to the even models


for T in H.even_two_torsion_points():
    T = H(T._coords)
    HT = H.to_even(T)
    # in the model with neutral element T, the group element K is the embedded point K + T
    ker = [HT((K + T)._coords) for K in (K1, K2)]
    if any(X[0] == 0 for X in ker + [ker[0] + ker[1]]):
        continue                                       # an odd kernel point: no theta null
    break

B = surface_from_null(cubical_22_null(ker))
assert B is not None, "no theta null point"
# B is the quotient of H, so isomorphic to H'
assert B.absolute_invariants() == Hp.absolute_invariants()

# the neutral element of B should be the image T' of T
Tp = on_Hp[preimage_index(T)]
# same surface in the same coordinates: h equal, d equal up to a scalar
same_eqs = (B._h == Hp._h and len(set(B._d[i]/Hp._d[i] for i in range(5))) == 1)
same_T = Tp.same_point(B.zero())
G = Hp.to_even(Hp(Tp._coords)) if Tp[0] != 0 else None
is_G = (G is not None and B == G)

# untranslate: translate back by the natural zero of H'
Bback = B.to_even(B(Hp.natural_zero()._coords))
print(Bback == Hp)

# TODO: evaluate points through 22-isogenies
# then evaluate H.nz through Φ : H_T --> B, and translate B back by Φ(H.nz)
# this probably wont give Hp.nz, so there is some confusion there, we should figure out what that is
