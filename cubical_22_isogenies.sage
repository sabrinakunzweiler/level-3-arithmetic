"""
Test harness for cubical (2,2)-isogeny formulas on level-3 (Hessian) abelian surfaces.

The ground truth is built from a commuting square, so no formula is involved in
producing it:

        E1 x E2   --- Phi : (3^k,3^k) --->   J  = Phi.codomain()
           |                                  |
           | eps1 x eps2  : (2,2)             | f : the (2,2)-isogeny we want
           v                                  v
       EE1 x EE2  --- Psi : (3^k,3^k) --->   J' = Psi.codomain()

Both chains use the SAME kernel scalars (a,b,c), and the second one is built on
the pushed-forward basis eps_i(P_i), eps_i(Q_i).  The two kernels then have
coprime order, so the square commutes:

        Psi o (eps1 x eps2)  =  f o Phi

Pushing a point of E1 x E2 down the two sides therefore gives a matched pair
(X, f(X)) with X on J and f(X) on J'.  Fill in `cubical_22` below and run
`test_formula()` to compare against those pairs.

Run with:   PYTHONPATH=. sage cubical_22_isogenies.sage
"""

from isogeny_chain_dim2 import *

import random

# ---------------------------------------------------------------- parameters

k = 4                       # length of the (3^k,3^k)-chain
l = 6                       # test points are sampled from the 5^l-torsion
p = 8 * 3**k * 5**l - 1
F1 = GF(p)
R.<x> = F1[]
Fp.<om> = GF(p**2, modulus=x**2 + x + 1)
omega = om

# p + 1 = 8 * 3^k * 5^l is divisible by 8, so the full 2-torsion is rational.


# ------------------------------------------------------------ the 3-power chain

def compute_33_chain(E1, E2, P1, P2, Q1, Q2, k, a, b, c):
    """
    (3^k,3^k)-isogeny chain out of E1 x E2 with kernel
    <(P1 + a*Q1, b*Q2), (b*Q1, P2 + c*Q2)>.

    Returns (Phi, H1, H2, A) with A the Hessian form of E1 x E2 and
    H1, H2 the Hessian models of E1, E2.  Raises on an inconsistent chain.
    """
    (Rk, Sk), (R_9, S_9) = translate_to_Hessian((P1, P2, Q1, Q2), k, (a, b, c), E1, E2)

    A = Rk._parent
    Phi = compute_isogeny_chain((Rk, Sk), (R_9, S_9), k - 1, (a, b, c))

    H2, H1 = A._elliptic_curves          # NOTE the order: A([H2-point, H1-point])

    # implicit consistency test: adding a kernel generator must not change the image
    Rand1 = E1.random_element()
    Rand2 = E2.random_element()
    base = Phi(A([H2.map_point(Rand2), H1.map_point(Rand1)]))

    t1 = Phi(A([H2.map_point(Rand2 + 3 * b * Q2),
                H1.map_point(Rand1 + 3 * (P1 + a * Q1))]))
    t2 = Phi(A([H2.map_point(Rand2 + 3 * (P2 + c * Q2)),
                H1.map_point(Rand1 + 3 * (b * Q1))]))

    if base != t1 or base != t2:
        raise ValueError("inconsistent (3^k,3^k)-chain")

    return Phi, H1, H2, A


# ------------------------------------------------------------------- the setup

class Setup:
    """Everything the test needs; see `setup()`."""

    def __init__(self, **kw):
        self.__dict__.update(kw)

    def push(self, Rand1, Rand2):
        """
        Ground truth. Given Rand1 in E1 and Rand2 in E2, return the matched pair
        (X, fX) with X = Phi(Rand1, Rand2) on J and fX = f(X) on J'.
        """
        X = self.Phi(self.A([self.H2.map_point(Rand2),
                             self.H1.map_point(Rand1)]))
        fX = self.Psi(self.AA([self.HH2.map_point(self.eps2(Rand2)),
                               self.HH1.map_point(self.eps1(Rand1))]))
        return X, fX

    def sample(self, odd_order=True):
        """
        A matched pair (X, f(X)) with all coordinates nonzero.  With
        odd_order=True the source point has order dividing 5^l, which keeps it
        away from the kernel of f and of Phi; set it False to sample freely.
        """
        cof = 8 * 3**k if odd_order else 1
        while True:
            Rand1 = cof * self.E1.random_element()
            Rand2 = cof * self.E2.random_element()
            X, fX = self.push(Rand1, Rand2)
            if prod(X) != 0 and prod(fX) != 0:
                return X, fX


def setup(verbose=True):
    """
    Build the commuting square and return a Setup.  Retries until both chains
    come out consistent.
    """
    while True:
        try:
            E1 = EllipticCurve(Fp, [1, 0])
            # "random" isogenous curve with the same product structure
            P = E1.random_element()
            E2 = E1.isogeny(P, algorithm='factored').codomain()

            # one random 2-torsion point on each factor -> diagonal (2,2)-isogeny
            b1 = E1.torsion_basis(2)
            b2 = E2.torsion_basis(2)
            TT1 = random.choice([b1[0], b1[1], b1[0] + b1[1]])
            TT2 = random.choice([b2[0], b2[1], b2[0] + b2[1]])

            eps1 = E1.isogeny(TT1)
            eps2 = E2.isogeny(TT2)
            EE1, EE2 = eps1.codomain(), eps2.codomain()

            # symplectic 3^k-torsion basis and a random chain kernel
            P1, P2, Q1, Q2 = create_basis(E1, E2, k, omega=omega)
            a = ZZ.random_element(3**(k - 1))
            b = 1 + 3 * ZZ.random_element(3**(k - 2))   # b != 0: first step non-diagonal
            c = ZZ.random_element(3**(k - 1))

            Phi, H1, H2, A = compute_33_chain(E1, E2, P1, P2, Q1, Q2, k, a, b, c)
            Psi, HH1, HH2, AA = compute_33_chain(
                EE1, EE2, eps1(P1), eps2(P2), eps1(Q1), eps2(Q2), k, a, b, c)
        except (ValueError, ZeroDivisionError, ArithmeticError) as e:
            if verbose:
                print(f"  retrying setup ({type(e).__name__}: {e})")
            continue

        J, JJ = Phi.codomain(), Psi.codomain()

        # the (2,2)-kernel of f on J: Phi-images of <(TT1,0),(0,TT2)>.
        # Phi has 3-power degree, so it is injective on the 2-torsion.
        K1 = Phi(A([H2.zero(), H1.map_point(TT1)]))
        K2 = Phi(A([H2.map_point(TT2), H1.zero()]))

        S = Setup(E1=E1, E2=E2, EE1=EE1, EE2=EE2, eps1=eps1, eps2=eps2,
                  TT1=TT1, TT2=TT2, Phi=Phi, Psi=Psi, A=A, AA=AA,
                  H1=H1, H2=H2, HH1=HH1, HH2=HH2, J=J, JJ=JJ,
                  kernel=(K1, K2), abc=(a, b, c))

        if verbose:
            print("J  =", J)
            print("J' =", JJ)
            print("(2,2)-kernel on J:")
            print("   K1 =", K1)
            print("   K2 =", K2)
        return S


# --------------------------------------------------------------- comparisons

def projectively_equal(u, v):
    """True iff the coordinate vectors u, v are proportional (all 2x2 minors vanish)."""
    u, v = list(u), list(v)
    assert len(u) == len(v)
    return all(u[i] * v[j] == u[j] * v[i]
               for i in range(len(u)) for j in range(i + 1, len(u)))


def ratio_vector(u, v):
    """
    Coordinatewise u[i]/v[i], or None where v[i] == 0.  Diagnostic: all entries
    equal means "right up to a global scalar"; entries differing by cube roots of
    unity in a fixed pattern means "right up to a theta-group element"; a zero
    pattern mismatch means the point itself is wrong.
    """
    return [None if vi == 0 else ui / vi for ui, vi in zip(list(u), list(v))]


def check_setup(S):
    """Sanity checks on the ground truth, independent of any formula."""
    print("J and J' are distinct surfaces:",
          S.J.absolute_invariants() != S.JJ.absolute_invariants())
    for name, K in zip(("K1", "K2"), S.kernel):
        try:
            print(f"{name} is 2-torsion:",
                  projectively_equal(K.cubical_dbl(), S.J.zero()))
        except Exception as e:
            print(f"{name} doubling failed ({type(e).__name__}: {e})")
    X, fX = S.sample()
    print("sample X  on J :", X)
    print("sample fX on J':", fX)


# ------------------------------------------------------------ YOUR FORMULA




def cubical_22(X, ker):
    """
    The cubical (2,2)-isogeny formula under test.

    INPUT:
    - X   : a point of J (AbelianSurfaceHessianPoint).  X[0..8] are its nine
            affine coordinates; these are a cubical lift, so the scaling is
            meaningful, not just the projective class.
    - ker : (K1, K2), generators of the (2,2)-kernel of f : J -> J', as points
            of J.  K1 + K2 is the third nonzero element.

    OUTPUT:
    - the nine coordinates of f(X) on J', as a list.  The codomain is implicit:
        `test_formula` compares projectively, so a global scalar is free.

    Tools available on a point: cubical_add(other, diff), cubical_dbl(),
    _translate(t), get_ratio(other), negate(), ZZZ(), normalize().
    On the surface: zero(), short_zero(), _cubical_s_form(), addition_matrix(),
    multiplication_by_m(m).
    """

    # for now just for evaluation of zero, but relative_lift is implemented
    # for later, when X != 0
    if X != S.J.zero():
        raise NotImplementedError("still need to do point eval")

    # take excellent lifts w.r.t. ~0 for our ker points
    K1 = S.kernel[0].excellent_lift()
    K2 = S.kernel[0].excellent_lift()
    K3 = (K1 + K2).excellent_lift()
    
    assert K1.cubical_dbl()._coords == S.J.zero()._coords
    assert K2.cubical_dbl()._coords == S.J.zero()._coords
    assert K3.cubical_dbl()._coords == S.J.zero()._coords

    ker = [S.J.zero(), K1, K2, K3]

    # following info from the slides?
    res = [sum([K[i]**2 for K in ker]) for i in range(9)]

    return res


# ------------------------------------------------------------------- the test

def test_formula(num_samples=5, S=None, verbose=True):
    """
    Compare cubical_22 against the ground-truth pairs.  Returns True iff every
    sample matches projectively.
    """
    if S is None:
        S = setup(verbose=verbose)

    ok = True
    for i in range(num_samples):
        X, fX = S.sample()
        out = cubical_22(X, S.kernel)
        match = projectively_equal(out, fX)
        ok = ok and match
        if verbose:
            print(f"sample {i}: {'OK' if match else 'MISMATCH'}")
            if not match:
                print("   formula :", list(out))
                print("   expected:", list(fX))
                print("   ratios  :", ratio_vector(out, fX))
    return ok


if __name__ == "__main__":
    S = setup()
    check_setup(S)
    K1 = S.kernel[0]

    # excellent lift: cubical [n]~K = ~0
    K1 = K1.excellent_lift()

    # relative lift (P + K1) relative to P and K1
    P = ((p+1) // 5)*S.J.random_point()
    K1.relative_lift(P)


    Z1 = S.JJ.zero()
    Z2 = cubical_22(S.J.zero(), S.kernel)

    for i in range(9):
        print(Z1[i]/Z2[i])
    
    # test_formula(5, S=S)
