"""
Isogenies of abelian surfaces in Hessian form: (ell,ell)-isogenies for a prime ell (H.prime_isogeny) and
(N,N)-isogenies for any N, as compositions of those (H.isogeny).

    sage: phi = H.isogeny([K1, K2])     # K1, K2 of order N generate a maximal isotropic subgroup of H[N]
    sage: phi.codomain()
    sage: phi(P)

For ell = 2 and primes ell > 3 the isogeny is the cubical trace formula (see `cubical_trace`), for ell = 3 the
(3,3)-chain code (see `_init_33`).

How it works for ell = 2. The cubical (2,2)-formula (a trace over the four kernel points)
needs a model of the domain in which the kernel is even: no point of the kernel has x00 = 0.
Such a model is a translation of H by an even two-torsion point S: the surface H_S is the same
embedded surface, with S as neutral element, and the group element g of H is the embedded point
g + S of H_S. Applied to the kernel and to P this gives f : H_S -> B, and f is a homomorphism of
(H_S, S) to (B, B.zero()). One checks that

    f(x) = Psi(x) + c,    c = f(0_H),

with Psi : H -> H' the true isogeny, so f : (H, 0) -> (B_c, c) is a homomorphism for the model
B_c of B with neutral element c. This B_c is the codomain; none of the translations is visible
to the user.
"""

import sys
sys.path.append(".")

from itertools import product

from sage.all import sqrt, is_prime, matrix, GF, ZZ, factor

from hessian_arithmetic_dim2 import AbelianSurfaceHessianForm
from hessian_morphisms_dim2 import AbelianSurfaceHessianMorphism


def surface_from_zero(coords, omega):
    """
    Rebuild the abelian surface whose theta null point is `coords` (nine
    coordinates), via Decru-Kunzweiler Prop. 3.8 and eq. 5. Returns the surface,
    or None if `coords` is not a valid theta null point.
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


def excellent_kernel_lifts(ker):
    """
    The excellent lifts (A1, A2, D) of K1, K2 and D = K1 - K2, for ker = (K1, K2).

    They are pinned up to ell-th roots of unity for ell > 3 (ell*P~ = 0~ and (ell+1)*P~ = P~), which no
    ell-th power sees. For ell = 2 only up to fourth roots of unity, see `relative_lifts`.
    """
    K1, K2 = ker
    return [K.excellent_lift() for K in (K1, K2, K1 - K2)]


def relative_lifts(ell, lifts, P=None):
    """
    The lifts of all P + i*K1 + j*K2, 0 <= i, j < ell, relative to P~, by cubical arithmetic.

    INPUT:
    - ell   : the order of K1 and K2 (a prime)
    - lifts : (A1, A2, D) as returned by `excellent_kernel_lifts`
    - P     : a point of the domain, or None for P = 0~; then these are the excellent lifts of the kernel

    OUTPUT: dictionaries (points, sigma) with keys (i,j): the lift of P + i*K1 + j*K2 is s*point with s^ell = sigma.

    The lifts of P+K1, P+K2, P+D are mu*(P+g) with mu^ell = lam (relative_lift), a root we often can't take.
    We only need ell-th powers, so we keep the pair (point, sigma): by homogeneity of cADD (degree 2 in the
    first argument, -1 in the difference), adding the excellent lift of g to (s_a*a, s_c*c) gives
    s_a^2/s_c * cADD(a, g, c), so sigma_new = sigma_a^2 / sigma_c, again without roots.

    For ell = 2 we have K1 + K2 = K1 - K2, so (1,1) is also the starting point D, and the lift of it has to be a
    fixed point: t*PD = cADD(s*PK1, K2, t*PD) = s^2/t * rho * PD, with rho = cADD(PK1, K2, PD) / PD = +-1,
    so t^2 = lam1 * rho. This replaces the sign correction on the third square.
    """
    A1, A2, D = lifts
    if P is None:
        P = A1._parent.zero()

    rel = {(0, 0): P, (1, 0): P + A1, (0, 1): P + A2, (1, ell-1): P + D}
    sigma = {(0, 0): P._parent._base_ring(1)}
    for g, Kg in [((1, 0), A1), ((0, 1), A2), ((1, ell-1), D)]:
        sigma[g] = P.get_ratio(Kg.cubical_three_point_ladder(P, rel[g], ell)[1])     # lam

    def add(new, x, Kg, d):
        # P+new = cADD(P+x, g, P+d), with the excellent lift Kg of g
        rel[new] = rel[x].cADD(Kg, rel[d])
        sigma[new] = sigma[x]**2 / sigma[d]

    for i in range(1, ell - 1):                                      # axes
        add((i+1, 0), (i, 0), A1, (i-1, 0))
    for j in range(1, ell - 1):
        add((0, j+1), (0, j), A2, (0, j-1))
    if ell == 2:
        sigma[(1, 1)] = sigma[(1, 0)] * rel[(1, 0)].cADD(A2, rel[(1, 1)]).get_ratio(rel[(1, 1)])
    else:
        add((1, 1), (1, 0), A2, (1, ell-1))                          # the column i = 1, from (1,0), (1,1) and (1,-1)
        for j in range(1, ell - 2):
            add((1, j+1), (1, j), A2, (1, j-1))
        for i in range(1, ell - 1):                                  # the rows
            for j in range(1, ell):
                add((i+1, j), (i, j), A1, (i-1, j))
    return rel, sigma


def cubical_trace(ell, lifts, P=None):
    """
    The cubical (ell,ell)-formula: the sum of the ell-th powers of the lifts of P + g, g in the kernel.
    For ell = 2 it has to be evaluated on the model of the domain in which the kernel is even.

    INPUT: ell and lifts as in `relative_lifts`, and a point P of the domain or None

    OUTPUT: the nine coordinates (a list) of f(P), or of the theta null point of the codomain when P is None.
    The scaling is meaningful only up to a global scalar.
    """
    rel, sigma = relative_lifts(ell, lifts, P)
    return [sum(sigma[g] * L._coords[m]**ell for g, L in rel.items()) for m in range(9)]


class AbelianSurfaceHessianIsogeny(AbelianSurfaceHessianMorphism):
    """
    An (ell,ell)-isogeny of abelian surfaces in Hessian form, from the cubical (ell,ell)-formula
    for ell = 2 and primes ell > 3, and from the (3,3)-chain code for ell = 3.

    The codomain is the model with neutral element f(0) (see the module docstring), so f is a
    homomorphism (domain, 0) -> (codomain, f(0)). For ell = 2 it is not necessarily the neutral element
    of the canonical codomain of a chain: that differs from f(0) by a two-torsion point.

    EXAMPLES::

        sage: phi = H.isogeny([K1, K2])
        sage: phi.codomain()
        sage: phi(H.zero()) == phi.codomain().zero()
        True
    """

    def __init__(self, domain, kernel):
        """
        INPUT:
        - domain: an irreducible abelian surface in Hessian form, in the even or the odd model
        - kernel: generators (K1, K2) of a maximal isotropic subgroup of domain[ell], ell prime

        Other kernels raise a NotImplementedError. For ell = 2 we first translate to a model in which the
        kernel is even (see the module docstring), for ell > 3 the formula applies to the domain itself.
        For ell = 3 see `_init_33`.
        """
        if not domain.is_irreducible():
            raise NotImplementedError("only implemented for irreducible surfaces")
        kernel = [domain(K._coords) for K in kernel]
        if len(kernel) != 2:
            raise NotImplementedError("only kernels with two generators are implemented")
        K1, K2 = kernel
        ell = K1.order()
        if ell == 1 or not is_prime(ell) or K2.order() != ell:
            raise NotImplementedError("the generators have to be non-zero points of the same prime order")
        if any(K2.same_point(i*K1) for i in range(ell)):
            raise NotImplementedError("the generators generate a group of order ell")
        if K1.weil_pairing(K2, ell) != 1:
            raise ValueError("the kernel is not isotropic")

        self._domain = domain
        self._base_ring = domain._base_ring
        self._ell = ell
        # the generators first, then the other non-zero points of the kernel
        self._kernel = [K1, K2] + [i*K1 + j*K2 for i in range(ell) for j in range(ell)
                                   if (i, j) not in [(0, 0), (1, 0), (0, 1)]]

        if ell == 3:
            # no cubical trace (there is no excellent lift of a 3-torsion point): the (3,3)-chain code
            self._init_33()
            return

        if ell == 2:
            # the model H_S of the domain in which the kernel is even
            self._translation_point, self._domain_S, self._kernel_S = self._find_translation()
        else:
            self._translation_point, self._domain_S, self._kernel_S = None, domain, [K1, K2]
        self._lifts = excellent_kernel_lifts(self._kernel_S)

        # the codomain B of H_S, and the image c of 0 on it
        null_point = cubical_trace(ell, self._lifts)
        if all(c == 0 for c in null_point):
            # seen exactly when Richelot says the codomain is a product of elliptic curves
            raise NotImplementedError("the formula degenerates, the codomain is probably a product of elliptic curves")
        B = surface_from_zero(null_point, domain._omega)
        assert B is not None, "no theta null point"
        P0 = self._domain_S(domain.zero()._coords)
        c = B(cubical_trace(ell, self._lifts, P0))
        self._codomain = B.translate_by(c).codomain()

        # the natural zero of the domain is mapped to that of the codomain; without one,
        # it is the neutral element c (translate_by would have kept the natural zero of B)
        nz = domain._natural_zero
        self._codomain._natural_zero = None if nz is None else self(domain(nz._coords))

    def _find_translation(self):
        """
        Find an even two-torsion point S of the domain such that the kernel is even in the model
        H_S, i.e. such that K1+S, K2+S, K1+K2+S have x00 != 0 there. Return (S, H_S, [K1+S, K2+S]).

        S = 0 is tried first, and S is not allowed to be in the kernel, since then 0 is a
        kernel point of H_S, which the formula for the image of 0 cannot handle.
        """
        domain = self._domain
        K1, K2, K3 = self._kernel

        def candidates():
            if domain.parity() == "even":
                yield domain.zero()
            for S in domain.even_two_torsion_points():
                S = domain(S._coords)
                if not S.same_point(domain.zero()):
                    yield S

        for S in candidates():
            if any(S.same_point(K) for K in self._kernel):
                continue
            HS = domain.to_even(S)
            ker_S = [HS((K + S)._coords) for K in (K1, K2)]
            if all(Q._coords[0] != 0 for Q in ker_S + [ker_S[0] + ker_S[1]]):
                return S, HS, ker_S

        raise NotImplementedError("no even two-torsion point over the base field makes the kernel even")

    def _init_33(self):
        """
        The (3,3)-isogeny, with the (3,3)-chain code of `compute_isogeny_chain` for one step (n = 1).

        That code works for the kernels <P1 + a Q1 + b Q2, P2 + b Q1 + c Q2> in the canonical basis P1, P2, Q1, Q2
        of the 3-torsion (27 of the 40 maximal isotropic subgroups): we decompose the generators in this basis to
        find (a, b, c), and take 9-torsion points above them from the covering basis, which fixes the level
        structure of the codomain. Another choice of the 9-torsion points gives another model of the same codomain.
        """
        from isogeny_chain_dim2 import compute_isogeny_chain

        domain = self._domain
        if domain.parity() != "even":
            raise NotImplementedError("(3,3)-isogenies are only implemented for the even model")
        P1, P2, Q1, Q2 = domain.canonical_basis()

        # the coordinates of the generators in the canonical basis, as a 2 x 4 matrix over F_3 = [A | B]
        coordinates = {}
        for i, j, k, l in product(range(3), repeat=4):
            coordinates[tuple((i*P1 + j*P2 + k*Q1 + l*Q2).normalize()._coords)] = (i, j, k, l)
        M = matrix(GF(3), [coordinates[tuple(K.normalize()._coords)] for K in self._kernel[:2]])
        if M[:, :2].det() == 0:
            raise NotImplementedError("only the kernels <P1 + a Q1 + b Q2, P2 + b Q1 + c Q2> are implemented, "
                                      "not those that meet <Q1, Q2>")

        # <P1 + a Q1 + b Q2, P2 + b' Q1 + c Q2>, with b = b' because the kernel is isotropic
        S = M[:, :2].inverse() * M[:, 2:]
        assert S[0, 1] == S[1, 0], "the kernel is not isotropic"
        a, b, c = [ZZ(S[0, 0]), ZZ(S[0, 1]), ZZ(S[1, 1])]

        # 9-torsion points above these
        R1, R2, S1, S2 = domain.covering_basis()
        L1 = R1 + a*S1 + b*S2
        L2 = R2 + b*S1 + c*S2
        self._chain = compute_isogeny_chain((L1, L2), (L1, L2), 1, (a, b, c))
        self._codomain = self._chain.codomain()

    def kernel(self):
        """
        Return the ell^2 - 1 non-zero points of the kernel, as points of the domain,
        the generators K1, K2 first.
        """
        return list(self._kernel)

    def degree(self):
        """
        Return the degree of `self`.
        """
        return len(self.kernel()) + 1

    def _evaluate(self, P):
        """
        Return the image of the point P of the domain: the (3,3)-chain, or the formula on the same coordinates, in H_S.
        """
        if self._ell == 3:
            return self._chain(P)
        return self._codomain(cubical_trace(self._ell, self._lifts, self._domain_S(P._coords)))

    def _repr_(self):
        """
        String representation.
        """
        n = sqrt(self.degree())
        return f"({n},{n})-isogeny\n domain: " + str(self.domain()) + "\n codomain: " + str(self.codomain())


class AbelianSurfaceHessianCompositeIsogeny(AbelianSurfaceHessianMorphism):
    """
    An (N,N)-isogeny of abelian surfaces in Hessian form, as the composition of (ell,ell)-isogenies of
    prime degree, one for every prime factor of N (with multiplicity).

    The order of the steps: first all (3,3)-steps, then the other primes 2, 5, 7, ... in increasing order.
    Each step is the prime isogeny with kernel (M/ell)*K1, (M/ell)*K2, with M the order of the generators at
    that point, and the generators are pushed through it.

    EXAMPLES::

        sage: phi = H.isogeny([K1, K2])     # K1, K2 of order 6 generating an isotropic subgroup, say
        sage: phi.codomain()
        sage: phi.prime_steps()
    """

    def __init__(self, domain, kernel):
        """
        INPUT:
        - domain: an irreducible abelian surface in Hessian form
        - kernel: generators (K1, K2) of a maximal isotropic subgroup of domain[N], both of order N
        """
        if not domain.is_irreducible():
            raise NotImplementedError("only implemented for irreducible surfaces")
        kernel = [domain(K._coords) for K in kernel]
        if len(kernel) != 2:
            raise NotImplementedError("only kernels with two generators are implemented")
        K1, K2 = kernel
        N = K1.order()
        if N == 1 or K2.order() != N:
            raise NotImplementedError("the generators have to be non-zero points of the same order")
        if K1.weil_pairing(K2, N) != 1:
            raise ValueError("the kernel is not isotropic")

        self._domain = domain
        self._base_ring = domain._base_ring
        self._N = N
        self._generators = [K1, K2]

        # TODO: the (3,3)-steps can be optimised with radical chains
        # TODO: for the other primes we can use an optimal strategy (the order of the multiplications and
        # evaluations); for now it is a slow multiplicative strategy: every step multiplies the generators
        # down to the points of order ell, and pushes both generators through the isogeny
        primes = []
        for ell, e in sorted(factor(N), key=lambda f: (f[0] != 3, f[0])):
            primes += [ell] * e

        self._steps = []
        S = domain
        G = [K1, K2]
        M = N
        for ell in primes:
            M //= ell
            phi = S.prime_isogeny([M * Gi for Gi in G])
            self._steps.append(phi)
            S = phi.codomain()
            if M > 1:
                # the generators are in the kernel after the last step, nothing to push
                G = [phi(Gi) for Gi in G]
        self._codomain = S

    def prime_steps(self):
        """
        Return the prime isogenies this isogeny is composed of, in the order they are applied.
        """
        return list(self._steps)

    def kernel(self):
        """
        Return the N^2 - 1 non-zero points of the kernel, as points of the domain, the generators first.
        """
        K1, K2 = self._generators
        N = self._N
        return [K1, K2] + [i*K1 + j*K2 for i in range(N) for j in range(N) if (i, j) not in [(0, 0), (1, 0), (0, 1)]]

    def degree(self):
        """
        Return the degree of `self`.
        """
        return self._N**2

    def _evaluate(self, P):
        """
        Return the image of the point P of the domain.
        """
        for phi in self._steps:
            P = phi(P)
        return P

    def _repr_(self):
        """
        String representation.
        """
        return f"({self._N},{self._N})-isogeny\n domain: " + str(self.domain()) + "\n codomain: " + str(self.codomain())


def isogeny_from_kernel(domain, kernel):
    """
    The (N,N)-isogeny of the surface `domain` with kernel generated by kernel = [K1, K2], both of order N:
    a prime isogeny if N is prime, otherwise a composition of prime isogenies.
    """
    if len(kernel) != 2:
        raise NotImplementedError("only kernels with two generators are implemented")
    kernel = [domain(K._coords) for K in kernel]
    N = kernel[0].order()
    if N == 1 or is_prime(N):
        return AbelianSurfaceHessianIsogeny(domain, kernel)
    return AbelianSurfaceHessianCompositeIsogeny(domain, kernel)
