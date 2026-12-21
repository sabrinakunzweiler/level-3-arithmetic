"""
Test harness for cubical (2,2)-isogeny formulas on level-3 (Hessian) abelian surfaces.

The ground truth is built from a commuting square, so no formula is involved in
producing it:

        E1 x E2   --- Phi : (3^k,3^k) --->   J  = Phi.codomain()
           |                                  |
           | eps : (2,2)                      | f : the (2,2)-isogeny we want
           v                                  v
       EE1 x EE2  --- Psi : (3^k,3^k) --->   J' = Psi.codomain()

Psi is built so that ker Psi = eps(ker Phi).  The two kernels then have coprime
order, so Psi o eps kills ker Phi and the square commutes:

        Psi o eps  =  f o Phi,       ker f = Phi(ker eps)

Pushing a point of E1 x E2 down the two sides therefore gives a matched pair
(X, f(X)) with X on J and f(X) on J'.  Fill in `cubical_22` below and run
`test_formula()` to compare against those pairs.

There are two ways to pick eps, and the choice MATTERS -- see
`classify_kernels`.  A point of (E1 x E2)[2] is odd on J (x0 == 0) exactly when
it lies on one of the two factors, i.e. has a zero component; there are 6 such
points, matching the 6 odd theta characteristics.  Hence:

  * `setup()`       eps = eps1 x eps2, a PRODUCT kernel <(T1,0),(0,T2)>.  It
                    always contains two of those 6 points, so Phi(ker eps) has
                    parity (odd, odd, even) -- 9 of the 15 maximal isotropic
                    subgroups are of this kind.  Odd 2-torsion admits an
                    excellent lift but never a canonical one, so the trace
                    formula cannot work here.

  * `setup_graph()` eps = psi : (P,Q) |-> (P+Q, P-Q) on E x E, a GRAPH kernel
                    {(T,T) : T in E[2]}.  No element has a zero component, so
                    Phi(ker psi) is all-even -- the remaining 6 subgroups.
                    This is the case the trace formula is stated for.

A third entry point drops the square entirely:

  * `setup_richelot()`  one chain from a random E1 x E2, no J'.  Ground truth is
                    `richelot_codomains(J)`, the absolute invariants of all 15
                    (2,2)-isogenous surfaces.  That checks the codomain's
                    isomorphism class only -- not the theta structure, not the
                    point map -- but it needs no second chain, so E1 and E2 are
                    unrelated and all 15 subgroups of J[2] are reachable from a
                    single chain.  `all_kernels(S)` lists them, `test_codomains(S)`
                    runs the formula at P = 0 against Richelot for each.

Run from the repository root with:
    PYTHONPATH=. sage -c "load('WIP/cubical_22_isogenies.sage')"

(Examples/Example_22-isogenies.sage is the short version of the demo below.)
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
        S1, S2 = self.eps(Rand1, Rand2)
        fX = self.Psi(self.AA([self.HH2.map_point(S2),
                               self.HH1.map_point(S1)]))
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
    Build the commuting square with a PRODUCT (2,2)-kernel and return a Setup.
    Retries until both chains come out consistent.

    NOTE: the kernel this produces always has parity (odd, odd, even) -- see the
    module docstring and `classify_kernels`.  Use `setup_graph()` for an
    all-even kernel.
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
                  eps=lambda R1, R2: (eps1(R1), eps2(R2)),
                  ker_pre=[(TT1, E2(0)), (E1(0), TT2)],
                  TT1=TT1, TT2=TT2, Phi=Phi, Psi=Psi, A=A, AA=AA,
                  H1=H1, H2=H2, HH1=HH1, HH2=HH2, J=J, JJ=JJ,
                  kernel=(K1, K2), abc=(a, b, c), kind="product")

        if verbose:
            _report(S)
        return S


def setup_richelot(verbose=True):
    """
    Random E1 x E2, ONE (3^k,3^k)-chain to J, and no second chain at all.

    Ground truth is Richelot on J (`richelot_codomains`), which pins down the
    codomain's isomorphism class but not its theta structure or the point map.
    In exchange this needs no commuting square, so:

      * E1 and E2 are unrelated -- E x E is not required,
      * every one of the 15 maximal isotropic subgroups of J[2] is available,
        in particular all 6 graph-type (all-even) ones, from a single chain.

    Use `all_kernels(S)` to enumerate them and `test_codomains(S)` to run the
    formula at P = 0 against Richelot for each.  Expected result: the 6 graph
    kernels all land on a correct (2,2)-isogenous surface, each a different one;
    the 9 product kernels produce no theta null point at all.

    `S.push`/`S.sample` are unavailable here (there is no J'); S.JJ is None.
    """
    while True:
        try:
            E1 = EllipticCurve(Fp, [1, 0])
            P = E1.random_element()
            E2 = E1.isogeny(P, algorithm='factored').codomain()

            P1, P2, Q1, Q2 = create_basis(E1, E2, k, omega=omega)
            a = ZZ.random_element(3**(k - 1))
            b = 1 + 3 * ZZ.random_element(3**(k - 2))
            c = ZZ.random_element(3**(k - 1))

            Phi, H1, H2, A = compute_33_chain(E1, E2, P1, P2, Q1, Q2, k, a, b, c)
        except (ValueError, ZeroDivisionError, ArithmeticError) as e:
            if verbose:
                print(f"  retrying setup_richelot ({type(e).__name__}: {e})")
            continue

        S = Setup(E1=E1, E2=E2, EE1=None, EE2=None, eps1=None, eps2=None,
                  eps=None, ker_pre=None, TT1=None, TT2=None,
                  Phi=Phi, Psi=None, A=A, AA=None,
                  H1=H1, H2=H2, HH1=None, HH2=None,
                  J=Phi.codomain(), JJ=None,
                  kernel=None, abc=(a, b, c), kind="richelot")

        # No distinguished kernel: callers pick from all_kernels(S) / graph_kernels(S).
        if verbose:
            _report(S)
        return S


def all_kernels(S):
    """
    All 15 maximal isotropic subgroups of J[2], as (label, (K1, K2)) pairs, the
    6 graph-type (all-even) ones first.

    A graph kernel is {(T, alpha(T))} for a group isomorphism
    alpha : E1[2] -> E2[2].  Any bijection of the three nonzero points is such an
    isomorphism, since the sum of two distinct nonzero elements is the third --
    so there are 6, one per permutation.  The 9 product kernels are
    <(T1,0),(0,T2)>.
    """
    from itertools import permutations

    nz1 = list(S.E1.torsion_basis(2))
    nz1.append(nz1[0] + nz1[1])
    nz2 = list(S.E2.torsion_basis(2))
    nz2.append(nz2[0] + nz2[1])

    def lift(u, v):
        """Phi of the point (u, v) in (E1 x E2)[2]; note the H2/H1 order."""
        return S.Phi(S.A([S.H2.map_point(v), S.H1.map_point(u)]))

    out = []
    for sigma in permutations(range(3)):
        out.append((f"graph {sigma}",
                    (lift(nz1[0], nz2[sigma[0]]), lift(nz1[1], nz2[sigma[1]]))))
    z1, z2 = S.E1(0), S.E2(0)
    for i in range(3):
        for j in range(3):
            out.append((f"product ({i},{j})",
                        (lift(nz1[i], z2), lift(z1, nz2[j]))))
    return out


def graph_kernels(S):
    """The 6 graph-type (all-even) kernels on J; the ones the formula works for."""
    return [kv for kv in all_kernels(S) if kv[0].startswith("graph")]


def product_kernels(S):
    """The 9 product-type kernels on J; each contains two odd points."""
    return [kv for kv in all_kernels(S) if kv[0].startswith("product")]


def setup_graph(verbose=True):
    """
    Build the commuting square with a GRAPH (2,2)-kernel on E x E:

        E x E   --- Phi : (3^k,3^k) --->   J
           |                                |
           | psi : (P,Q) |-> (P+Q, P-Q)     | f
           v                                v
        E x E   --- Psi : (3^k,3^k) --->   J'

    ker psi = {(T,T) : T in E[2]} is the diagonal, a graph-type maximal isotropic
    subgroup, so Phi(ker psi) consists of three EVEN 2-torsion points.  (psi is a
    (2,2)-isogeny: its kernel has order 4 and is isotropic, since
    e((T,T),(T',T')) = e(T,T')^2 = 1.  Its codomain is E x E again, because
    psi o psi = [2].)

    Writing the chain kernel in the basis (P1,Q1 | P2,Q2) of (E x E)[3^k] as the
    rows (1,a | 0,b) and (0,b | 1,c), its psi-image G1, G2 satisfies

        (G1+G2)/2 = (1, (a+2b+c)/2 | 0, (a-c)/2  )
        (G1-G2)/2 = (0, (a-c)/2    | 1, (a-2b+c)/2)

    which is again of the standard shape, with the SAME b' in both rows.  So the
    second chain runs on the same curves and the same basis, only with scalars

        a' = (a+2b+c)/2,   b' = (a-c)/2,   c' = (a-2b+c)/2       (mod 3^k)

    and no change of basis is needed.  2 is invertible mod 3^k, and
    (G1 +- G2)/2 generate the same group as G1, G2.
    """
    N = 3**k
    inv2 = ZZ(2).inverse_mod(N)

    E = EllipticCurve(Fp, [1, 0])            # supersingular: p = 3 mod 4

    # The SAME basis on both factors.  create_basis cannot be used as-is here:
    # E.torsion_basis is randomized, so on E1 = E2 = E it returns two unrelated
    # bases.  Take its factor-1 answer and reuse it on factor 2; the requirement
    # e(P1,Q1) = e(P2,Q2) is then automatic, and so is isotropy of the kernel,
    # since e((P1+aQ1, bQ2), (bQ1, P2+cQ2)) = e(P,Q)^b * e(Q,P)^b = 1.
    P1, _, Q1, _ = create_basis(E, E, k, omega=omega)
    P2, Q2 = P1, Q1

    while True:
        try:
            # b != 0 mod 3 for the first chain, b' != 0 mod 3 for the second
            # (b' = (a-c)/2, so that asks for a != c mod 3)
            a = ZZ.random_element(N)
            b = ZZ.random_element(N)
            c = ZZ.random_element(N)
            if b % 3 == 0 or (a - c) % 3 == 0:
                continue

            aa = (a + 2 * b + c) * inv2 % N
            bb = (a - c) * inv2 % N
            cc = (a - 2 * b + c) * inv2 % N

            Phi, H1, H2, A = compute_33_chain(E, E, P1, P2, Q1, Q2, k, a, b, c)
            Psi, HH1, HH2, AA = compute_33_chain(E, E, P1, P2, Q1, Q2, k, aa, bb, cc)
        except (ValueError, ZeroDivisionError, ArithmeticError, AssertionError) as e:
            if verbose:
                print(f"  retrying setup_graph ({type(e).__name__}: {e})")
            continue

        J, JJ = Phi.codomain(), Psi.codomain()

        # the (2,2)-kernel of f on J: Phi-images of the diagonal <(Ta,Ta),(Tb,Tb)>
        Ta, Tb = E.torsion_basis(2)
        K1 = Phi(A([H2.map_point(Ta), H1.map_point(Ta)]))
        K2 = Phi(A([H2.map_point(Tb), H1.map_point(Tb)]))

        S = Setup(E1=E, E2=E, EE1=E, EE2=E, eps1=None, eps2=None,
                  eps=lambda R1, R2: (R1 + R2, R1 - R2),
                  ker_pre=[(Ta, Ta), (Tb, Tb)],
                  TT1=Ta, TT2=Tb, Phi=Phi, Psi=Psi, A=A, AA=AA,
                  H1=H1, H2=H2, HH1=HH1, HH2=HH2, J=J, JJ=JJ,
                  kernel=(K1, K2), abc=(a, b, c), abc2=(aa, bb, cc),
                  kind="graph")

        if verbose:
            _report(S)
        return S


def _report(S):
    print(f"kernel type: {S.kind}")
    print("J  =", S.J)
    if S.JJ is not None:
        print("J' =", S.JJ)
    if S.kernel is None:
        # setup_richelot: no J' and no distinguished kernel to show
        print("ground truth: Richelot on J.curve(); kernels via all_kernels(S)")
        return
    print("(2,2)-kernel on J   (odd = x0 == 0):")
    K1, K2 = S.kernel
    for name, K in (("K1", K1), ("K2", K2), ("K1+K2", K1 + K2)):
        print(f"   {name:6s} {'odd ' if K[0] == 0 else 'even'}  {K}")


# --------------------------------------------------------------- comparisons

def test_codomains(S, kernels=None, verbose=True):
    """
    Run the formula at P = 0 for each kernel and check the codomain against
    Richelot.  Needs no second chain, so it works with `setup_richelot`.

    For each kernel this reports whether the trace sum
      * produced a valid theta null point at all  (`surface_from_zero`), and
      * landed on one of the 15 (2,2)-isogenous surfaces of J.

    Expected, given the parity census: the 6 graph kernels pass both, the 9
    product kernels fail the first (their odd elements have no canonical lift).

    Returns {label: (is_theta_null, is_22_isogenous)}.
    """
    if kernels is None:
        kernels = all_kernels(S)
    rich = richelot_codomains(S.J, verbose=verbose)
    iJ = S.J.absolute_invariants()

    res = {}
    for label, ker in kernels:
        try:
            out = cubical_22(S.J.zero(), ker)
        except Exception as e:
            res[label] = (False, False)
            if verbose:
                print(f"  {label:16s} formula raised {type(e).__name__}: "
                      f"{str(e).split(chr(10))[0][:60]}")
            continue
        B = surface_from_zero(out)
        if B is None:
            res[label] = (False, False)
            if verbose:
                print(f"  {label:16s} not a theta null point")
            continue
        iB = B.absolute_invariants()
        ok = rich is not None and iB in rich
        res[label] = (True, ok)
        if verbose:
            # NB: digit literals inside an f-string get mangled by the Sage
            # preparser into _sage_const_2 etc, so use .format on a plain string.
            print("  {:16s} theta null: yes   (2,2)-isogenous to J: {}{}".format(
                label, ok, "   (but equals J itself!)" if iB == iJ else ""))
    if verbose:
        good = [l for l, (t, o) in res.items() if t and o]
        print(f"\n  passed: {len(good)} of {len(res)}  ->  {good}")
    return res


def projectively_equal(u, v):
    """True iff the coordinate vectors u, v are proportional (all 2x2 minors vanish)."""
    u, v = list(u), list(v)
    assert len(u) == len(v)
    return all(u[i] * v[j] == u[j] * v[i]
               for i in range(len(u)) for j in range(i + 1, len(u)))


def surface_from_zero(coords):
    """
    Rebuild the abelian surface whose theta null point is `coords` (nine
    coordinates), via Decru-Kunzweiler Prop. 3.8 and eq. 5.  Returns the surface,
    or None if `coords` is not a valid theta null point.

    This is the ground-truth-free test: a candidate output of the (2,2)-formula
    at P = 0 is only a theta null point if this succeeds.  Round-tripping J' 's
    own theta null through it reproduces J', so the test is sound.
    """
    t0, t1, t2, t3, t4 = coords[0], coords[1], coords[3], coords[4], coords[5]
    K = t0.parent()
    try:
        f = lambda a, b, x, y, z: \
            -(a**3 + 2*b**3 - (x**3 + y**3 + z**3)) / (3*a*b**2 - 3*x*y*z)
        # every entry must be a field element: _curve_GH reads the field off h[0],
        # so a literal 1 here makes it ZZ and the invariants blow up later.
        h = tuple(K(v) for v in
                  (1, f(t0, t1, t2, t3, t4), f(t0, t2, t1, t3, t4),
                      f(t0, t3, t1, t2, t4), f(t0, t4, t1, t2, t3)))
        x0, x1, x2, x3, x4 = h
        d = (4*x0**3 + x1**3 + x2**3 + x3**3 + x4**3,
             3*(x0*x1**2 + x2*x3*x4), 3*(x0*x2**2 + x1*x3*x4),
             3*(x0*x3**2 + x1*x2*x4), 3*(x0*x4**2 + x1*x2*x3))
        return AbelianSurfaceHessianForm([d, h], omega=omega, OO=list(coords))
    except (ZeroDivisionError, AssertionError, ValueError, TypeError):
        return None


def richelot_codomains(surface, verbose=True):
    """
    The absolute invariants of all (2,2)-isogenous surfaces of `surface`, via
    Richelot.

    A maximal isotropic subgroup of J[2] is the same thing as a factorization of
    the sextic f into three quadratics, i.e. a partition of its six roots into
    three pairs -- 15 of each, matching the 15 subgroups of `classify_kernels`.
    For f = f1*f2*f3 with fi = ai*x^2 + bi*x + ci and delta = det(ai,bi,ci), the
    Richelot codomain is y^2 = g1*g2*g3 with

        g1 = (f2' f3 - f3' f2) / delta,   and cyclically.

    delta == 0 is the degenerate case, where the codomain is a product of
    elliptic curves; those are reported separately.

    This is ground truth for the codomain's isomorphism class only -- it says
    nothing about the theta structure or the point map.  Its value here is that
    it does not use the second (3^k,3^k)-chain, so it is independent of the
    commuting square.
    """
    from itertools import combinations

    C = surface.curve()
    f = C.hyperelliptic_polynomials()[0]
    R = f.parent()
    x = R.gen()
    lc = f.leading_coefficient()
    rts = f.roots(multiplicities=False)
    if verbose:
        print(f"sextic splits over the base field: {len(rts) == 6}"
              f" ({len(rts)} roots, degree {f.degree()})")
    if len(rts) != 6:
        return None

    out, degenerate = [], 0
    for pair1 in combinations(range(6), 2):
        rest = [i for i in range(6) if i not in pair1]
        for pair2 in combinations(rest, 2):
            pair3 = tuple(i for i in rest if i not in pair2)
            # order blocks by least element, so each of the 15 partitions appears once
            if not (pair1[0] < pair2[0] < pair3[0]):
                continue
            quads = [(x - rts[i]) * (x - rts[j]) for (i, j) in (pair1, pair2, pair3)]
            quads[0] = lc * quads[0]
            co = [[q[2], q[1], q[0]] for q in quads]
            delta = matrix(co).determinant()
            if delta == 0:
                degenerate += 1
                continue
            g = [(quads[(i + 1) % 3].derivative() * quads[(i + 2) % 3]
                  - quads[(i + 2) % 3].derivative() * quads[(i + 1) % 3]) / delta
                 for i in range(3)]
            try:
                CC = HyperellipticCurve(g[0] * g[1] * g[2])
                out.append(CC.absolute_igusa_invariants_kohel())
            except (ValueError, ArithmeticError):
                degenerate += 1

    if verbose:
        print(f"Richelot codomains: {len(out)} irreducible, {degenerate} degenerate"
              f" (product of elliptic curves)")
    return out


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
    if S.kernel is None:
        print("no distinguished kernel (setup_richelot): nothing to check here;"
              " use test_codomains(S)")
        return
    if S.JJ is not None:
        print("J and J' are distinct surfaces:",
              S.J.absolute_invariants() != S.JJ.absolute_invariants())
    for name, K in zip(("K1", "K2"), S.kernel):
        try:
            print(f"{name} is 2-torsion:",
                  projectively_equal(K.cubical_dbl(), S.J.zero()))
        except Exception as e:
            print(f"{name} doubling failed ({type(e).__name__}: {e})")

    if S.JJ is None:          # setup_richelot: no J', so nothing further to check
        return

    # the square really commutes: translating the source by a preimage of a
    # kernel generator must move X by that generator and leave f(X) alone.
    cof = 8 * 3**k
    R1 = cof * S.E1.random_element()
    R2 = cof * S.E2.random_element()
    X, fX = S.push(R1, R2)
    for (name, K, (d1, d2)) in zip(("K1", "K2"), S.kernel, S.ker_pre):
        Xd, fXd = S.push(R1 + d1, R2 + d2)
        print(f"f is constant on X + {name}: {projectively_equal(fXd, fX)}"
              f"   (and X moved: {not projectively_equal(Xd, X)},"
              f" to X + {name}: {projectively_equal(Xd, X + K)})")

    X, fX = S.sample()
    print("sample X  on J :", X)
    print("sample fX on J':", fX)


def classify_kernels(S, verbose=True):
    """
    Classify all 15 maximal isotropic subgroups of (E1 x E2)[2] by the parity of
    their Phi-images on J (odd = x0 == 0).  Needs no formula and no ground truth.

    Reports the tally as (type, #odd) -> count.  Observed, and the reason
    `setup_graph` exists:

        ('graph',   0) -> 6        all-even, usable
        ('product', 2) -> 9        contains odd 2-torsion, unusable
    """
    a1, b1 = S.E1.torsion_basis(2)
    a2, b2 = S.E2.torsion_basis(2)
    T1 = [S.E1(0), a1, b1, a1 + b1]
    T2 = [S.E2(0), a2, b2, a2 + b2]
    idx = [(i, j) for i in range(4) for j in range(4)]

    img = {u: S.Phi(S.A([S.H2.map_point(T2[u[1]]), S.H1.map_point(T1[u[0]])]))
           for u in idx}
    par = {u: (img[u][0] == 0) for u in idx if u != (0, 0)}

    # the F_2-vector space structure, done on indices
    _xor = [[0, 1, 2, 3], [1, 0, 3, 2], [2, 3, 0, 1], [3, 2, 1, 0]]
    add = lambda u, v: (_xor[u[0]][v[0]], _xor[u[1]][v[1]])
    # e_2 on E[2] is trivial exactly on dependent pairs
    e2 = lambda x, y: 1 if (x == 0 or y == 0 or x == y) else -1
    pairing = lambda u, v: e2(u[0], v[0]) * e2(u[1], v[1])

    lagr = set()
    for u in par:
        for v in par:
            if u != v and pairing(u, v) == 1:
                g = frozenset([u, v, add(u, v)])
                if len(g) == 3:
                    lagr.add(g)

    # product type <=> some element lies on a single factor
    def kind(g):
        return ("product" if any(x[1] == 0 for x in g) and any(x[0] == 0 for x in g)
                else "graph")

    tally = {}
    for g in lagr:
        key = (kind(g), sum(par[x] for x in g))
        tally[key] = tally.get(key, 0) + 1

    if verbose:
        print(f"nonzero 2-torsion on J: {sum(par.values())} odd,"
              f" {len(par) - sum(par.values())} even")
        print(f"maximal isotropic subgroups: {len(lagr)} (of 15)")
        for key in sorted(tally):
            print(f"   {key} -> {tally[key]}")
    return tally


# ------------------------------------------------------------ YOUR FORMULA


def relative_kernel(ker, P):
    """
    The SQUARES of P~ and of the relative lifts of P+K for K in ker (four lists of 9 coordinates),
    root-free: a relative lift needs a square root of lam (relative_lift), its square is lam * (P+K)^2.
    for now for (2,2)-isogenies

    Compatibility of the three lifts, also without roots.  With r_i = mu_i * PK_i (mu_i^2 = lam_i)
    and cADD of degree 2 in the first argument and -1 in the difference,
        defect(r) = r3 / cADD(r1, K2, r3) = (lam3 / lam1) * defect(PK).
    Relative lifts are only pinned up to sign, which the defect does not see, so unlike in
    `excellent_kernel` we cannot rescale K3~ by i: instead (K3~ -> i K3~ sends lam3 -> -lam3)
    the third square gets a minus sign.
    """
    K1, K2 = ker
    K3 = K1 + K2
    K1, K2, K3 = [ K.excellent_lift() for K in [K1, K2, K3] ]
    sq1, lam1, PK1 = K1.relative_lift_squared(P)
    sq2, lam2, PK2 = K2.relative_lift_squared(P)
    sq3, lam3, PK3 = K3.relative_lift_squared(P)

    defect = lam3 / lam1 * PK3.get_ratio(PK1.cubical_add(K2, PK3))
    assert defect in (1, -1), f"unexpected cubical-addition defect {defect}"
    if defect == -1:
        sq3 = [-c for c in sq3]

    return [[c**2 for c in P._coords], sq1, sq2, sq3]


def excellent_kernel(ker):
    """
    takes an excellent lift, e.g. relative kernel with P = ~0
    for now only for (2,2)-isogenies
    """
    Zero = ker[0]._parent.zero()
    K1, K2 = ker
    K3 = K1 + K2
    K1, K2, K3 = [ K.excellent_lift() for K in [K1, K2, K3] ]

    # make sure all kernel points compatible
    defect = K3.get_ratio(K1.cubical_add(K2, K3))
    assert defect in (1, -1), f"unexpected cubical-addition defect {defect}"
    if defect == -1:
        K3 = K3.scale(Fp(-1).sqrt())
        assert K3.get_ratio(K1.cubical_add(K2, K3)) == 1

    return [Zero, K1, K2, K3]


def cubical_22(ker, P=None):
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
    if P is None:
        # assume just codomain computation
        squares = [[c**2 for c in K._coords] for K in excellent_kernel(ker)]
    else:
        # assume evaluation of P under isogeny A --> A/ker
        squares = relative_kernel(ker, P)

    return [sum(sq[i] for sq in squares) for i in range(9)]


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


# Sage's load() execs this file with __name__ == "__main__", so a script that
# does load("cubical_22_isogenies.sage") to reuse the setup would run the demo
# below too.  Such a script can set SKIP_MAIN = True before loading.
def demo_all_kernels():
    """ the codomains of all 6 even kernels of one chain, against Richelot (the old demo) """
    # random E1 x E2 --> H, one (3^k,3^k)-chain, no second chain
    S = setup_richelot()
    H = S.J

    # all 15 maximal isotropic subgroups of H[2], keeping the ones with no odd
    # element (x0 == 0).  These are exactly the 6 graph-type ones; selecting by
    # parity rather than by construction is the property the formula needs.
    kernels = all_kernels(S)
    even = [(label, ker) for label, ker in kernels
            if all(K[0] != 0 for K in (ker[0], ker[1], ker[0] + ker[1]))]
    print("\neven kernels: {} of {}".format(len(even), len(kernels)))

    # the codomain H_i of each, read off the formula's theta null point at P = 0
    codomains = []
    for label, ker in even:
        B = surface_from_zero(cubical_22(ker))
        assert B is not None, "{}: formula gave no theta null point".format(label)
        codomains.append((label, B.absolute_invariants()))

    # ground truth: the (2,2)-isogenous curves of H.curve(), via Richelot
    print()
    rich = richelot_codomains(H)
    print()
    for label, iB in codomains:
        print("  {:16s} Richelot-isogenous to H: {}".format(label, iB in rich))
    print("\nall {} codomains appear as Richelot isogenies of H.curve(): {}".format(
        len(codomains), all(iB in rich for _, iB in codomains)))
    print("distinct among them: {} of {}".format(
        len(set(i for _, i in codomains)), len(codomains)))

    # Point evaluation is still a stub in cubical_22; once it is filled in, the
    # strongest formula-only test is that the output is invariant under
    # X |-> X + T for T in the kernel, which needs no theta-structure matching:
    #     X, _ = S.sample()
    #     all(projectively_equal(cubical_22(X + K, S.kernel),
    #                            cubical_22(X, S.kernel)) for K in S.kernel)
    # Comparing against Psi with test_formula needs setup_graph()'s square, plus
    # the one-time change of basis between the two theta structures (see above).
    # test_formula(5, S=S)


if __name__ == "__main__" and not globals().get("SKIP_MAIN", False):
    """
    One kernel, one chain, step by step:

        E1 x E2 --Phi--> H                    Phi, Psi: (3^k,3^k)-chains
           | phi1 x phi2 (diagonal)  | ?
        E3 x E4 --Psi--> H'

    K = ker(phi1 x phi2) = <(T1,0),(0,T2)> goes to H as Phi(K), two odd points and one even one, so the
    (2,2)-formula cannot be applied on H.  Instead:
      1. choose an even two-torsion point S of H such that Phi(K) is all even in the model H_S
      2. H_S = H.to_even(S); the group element K is the embedded point K + S
      3. the (2,2)-formula gives B = H_S / K, and evaluates the embedded point nz = (coordinates of
         H's natural zero), which is two-torsion in H_S, to f(nz) on B
      4. untranslate: B.to_even(f(nz)); we hope for H' with its natural zero
    """
    S_ = setup()
    H, Hp = S_.J, S_.JJ
    K1, K2 = S_.kernel
    K3 = K1 + K2
    nz = H.natural_zero()

    print("\n1. an even S with Phi(K) all even in H_S")
    for T in H.even_two_torsion_points():
        T = H(T._coords)
        if T.same_point(K3):
            continue                                  # then K3 + T = 0: nz lies in the kernel
        HT = H.to_even(T)
        ker = [HT((K + T)._coords) for K in (K1, K2)]
        if all(Q[0] != 0 for Q in ker + [ker[0] + ker[1]]):
            break
    else:
        raise ValueError("no admissible S, try again")
    print("   S =", T)

    print("\n2. the kernel in H_S is the embedded points K + S")
    print("   ", [(Q[0] != 0) for Q in ker], " (x0 != 0, so even)")

    print("\n3. (2,2)-formula H_S -> B")
    B = surface_from_zero(cubical_22(ker))
    assert B is not None, "no theta null point"
    print("   B has the invariants of H':", B.absolute_invariants() == Hp.absolute_invariants())
    P = HT(nz._coords)
    assert P + P == HT.zero()
    out = cubical_22(ker, P)
    fnz = B(out)
    print("   f(nz) is on B, two-torsion in B:", fnz + fnz == B.zero())
    print("   f(nz) is the natural zero of H':", projectively_equal(out, Hp.natural_zero()._coords))

    print("\n4. untranslate by f(nz)")
    Bback = B.to_even(fnz)
    print("   B.to_even(f(nz)) == H':", Bback == Hp)

    print("\n5. ground truth from the second chain: T' = Psi(S) for S = Phi(t), t in (E1 x E2)[2]")
    b1, b2 = S_.E1.torsion_basis(2), S_.E2.torsion_basis(2)
    E1_2 = [i*b1[0] + j*b1[1] for i in range(2) for j in range(2)]
    E2_2 = [i*b2[0] + j*b2[1] for i in range(2) for j in range(2)]
    for t1 in E1_2:
        for t2 in E2_2:
            X, fX = S_.push(t1, t2)
            if X.same_point(T):
                Tp = fX
    n_B = B.zero()                                    # f(S) on B, the neutral element of B
    print("   B.zero() is nz' (the neutral element of H'):", projectively_equal(n_B._coords, Hp.natural_zero()._coords))
    print("   B.zero() + T' is f(nz) (H' law):", projectively_equal((Hp(n_B._coords) + Hp(Tp._coords))._coords, fnz._coords))
    print("   nz' = f(nz) + T' (B law):       ", projectively_equal((fnz + B(Tp._coords))._coords, Hp.natural_zero()._coords))

    print("\n6. generic points: a point X of odd order, pushed through the formula and through the second chain")
    print("   expected: f(X) = Psi(X) + f(nz) in the group law of H'")
    check6 = []
    for _ in range(5):
        X, fX = S_.sample()
        fX_formula = B(cubical_22(ker, HT(X._coords)))
        check6.append(projectively_equal((Hp(fX_formula._coords) + Hp(fnz._coords))._coords, Hp(fX._coords)))
    print("  ", check6)

    print("\n7. B_c = B.to_even(f(nz)): f is a homomorphism (H, nz) -> (B_c, c), torsion and pairings")
    Bc = Bback
    F = lambda X: Bc(cubical_22(ker, HT(X._coords)))

    # (a) homomorphism: f(x + y) = f(x) + f(y), the sum on the left in H, on the right in B_c
    hom = []
    for _ in range(5):
        x, y = H.random_point(), H.random_point()
        hom.append(F(x + y) == F(x) + F(y))
    print("   f(x+y) = f(x) + f(y) in B_c:", hom)
    print("   f(nz) is the neutral element of B_c:", F(nz) == Bc.zero())

    # (b) torsion: a point of order dividing 3^k goes to a point of order dividing 3^k
    cof = 8 * 5**l                           # kills the 8 * 5^l part of p + 1, leaves the 3^k-torsion
    tors = []
    for _ in range(3):
        X1, _ = S_.push(cof * S_.E1.random_element(), cof * S_.E2.random_element())
        tors.append((3**k * X1 == H.zero(), 3**k * F(X1) == Bc.zero()))
    print("   (3^k X = 0, 3^k f(X) = 0) for three points X:", tors)
    print("   2-torsion goes to 2-torsion:", all(2 * F(H(T._coords)) == Bc.zero() for T in H.even_two_torsion_points()))

    # (c) Weil pairing: for f with dual f^ f = [2] we expect e_n(f(x), f(y)) = e_n(x, y)^2 (n odd)
    # Points of E1 x E2 of order n coprime to 3 pair nontrivially after Phi: e_n(Phi x, Phi y) = e_n(x, y)^(3^k).
    # (For n = 3^k the images of the 3^k-torsion pair trivially, so we use n = 5.)
    n = 5
    U1, U2 = S_.E1.torsion_basis(n)
    V1, V2 = S_.E2.torsion_basis(n)
    O1, O2 = S_.E1(0), S_.E2(0)
    pair = []
    for (x1, x2), (y1, y2) in [((U1, O2), (U2, O2)), ((O1, V1), (O2, V2)), ((U1, V1), (U2, V2)), ((U1, V2), (U2, V1))]:
        X, fX = S_.push(x1, x2)
        Y, fY = S_.push(y1, y2)
        e, ef, ep = X.weil_pairing(Y, n), F(X).weil_pairing(F(Y), n), fX.weil_pairing(fY, n)
        pair.append((e.multiplicative_order(), [m for m in (1, 2, -1, -2, 4) if ef == e**m], ep == ef))
    print("   (order of e_n(x,y), exponents m with e_n(fx,fy) = e_n(x,y)^m, equal to the pairing of Psi(x), Psi(y) on H'):")
    print("  ", pair)

    print("\n8. the class: H.isogeny([K1, K2]) does steps 1-4 by itself, the translation is hidden")
    phi = H.isogeny([K1, K2])
    print("   same S as in step 1:", phi._translation_point.same_point(T), "(another S gives another model of the same codomain)")
    print("   codomain has the invariants of H':", phi.codomain().absolute_invariants() == Hp.absolute_invariants())
    print("   f(nz) is the neutral element of the codomain:", phi(nz) == phi.codomain().zero())
    # the pairings do not depend on the model: e_5(f x, f y) = e_5(Psi x, Psi y) = e_5(x, y)^2
    pair_phi = []
    for (x1, x2), (y1, y2) in [((U1, O2), (U2, O2)), ((O1, V1), (O2, V2)), ((U1, V1), (U2, V2)), ((U1, V2), (U2, V1))]:
        X, fX = S_.push(x1, x2)
        Y, fY = S_.push(y1, y2)
        pair_phi.append((phi(X).weil_pairing(phi(Y), n) == fX.weil_pairing(fY, n), phi(X).weil_pairing(phi(Y), n) == X.weil_pairing(Y, n)**2))
    print("   (equal to the pairing of Psi(x), Psi(y) on H', equal to e_5(x,y)^2):")
    print("  ", pair_phi)