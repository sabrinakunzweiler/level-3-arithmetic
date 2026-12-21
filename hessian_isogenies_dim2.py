"""
Cubical (2,2)-isogenies of abelian surfaces in Hessian form.

    sage: phi = H.isogeny([K1, K2])     # K1, K2 generate a maximal isotropic subgroup of H[2]
    sage: phi.codomain()
    sage: phi(P)

How it works. The cubical (2,2)-formula (a trace over the four kernel points, see `cubical_22`)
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

from sage.all import sqrt

from hessian_arithmetic_dim2 import AbelianSurfaceHessianForm, EvenHessianSurface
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


def relative_kernel_squares(ker, P):
    """
    The SQUARES of P~ and of the relative lifts of P+K for K in ker (four lists of 9 coordinates),
    root-free: a relative lift needs a square root of lam (relative_lift), its square is lam * (P+K)^2.
    For (2,2)-isogenies.

    Compatibility of the three lifts, also without roots.  With r_i = mu_i * PK_i (mu_i^2 = lam_i)
    and cADD of degree 2 in the first argument and -1 in the difference,
        defect(r) = r3 / cADD(r1, K2, r3) = (lam3 / lam1) * defect(PK).
    Relative lifts are only pinned up to sign, which the defect does not see, so unlike in
    `excellent_kernel_squares` we cannot rescale K3~ by i: instead (K3~ -> i K3~ sends lam3 -> -lam3)
    the third square gets a minus sign.
    """
    K1, K2 = ker
    K3 = K1 + K2
    K1, K2, K3 = [K.excellent_lift() for K in [K1, K2, K3]]
    sq1, lam1, PK1 = K1.relative_lift_squared(P)
    sq2, lam2, PK2 = K2.relative_lift_squared(P)
    sq3, lam3, PK3 = K3.relative_lift_squared(P)

    defect = lam3 / lam1 * PK3.get_ratio(PK1.cubical_add(K2, PK3))
    assert defect in (1, -1), f"unexpected cubical-addition defect {defect}"
    if defect == -1:
        sq3 = [-c for c in sq3]

    return [[c**2 for c in P._coords], sq1, sq2, sq3]


def excellent_kernel_squares(ker):
    """
    The squares of the excellent lifts of 0, K1, K2, K3 = K1 + K2 (four lists of 9 coordinates).
    For (2,2)-isogenies.

    The lifts of K1, K2, K3 are only pinned up to a fourth root of unity, so they have to be made
    compatible: if cADD(K1, K2, K3) differs from K3 by -1, we scale K3 by i, which sends the
    squares of K3 to their negative.
    """
    Zero = ker[0]._parent.zero()
    K1, K2 = ker
    K3 = K1 + K2
    K1, K2, K3 = [K.excellent_lift() for K in [K1, K2, K3]]

    defect = K3.get_ratio(K1.cubical_add(K2, K3))
    assert defect in (1, -1), f"unexpected cubical-addition defect {defect}"
    squares = [[c**2 for c in K._coords] for K in [Zero, K1, K2, K3]]
    if defect == -1:
        squares[3] = [-c for c in squares[3]]
    return squares


def cubical_22(ker, P=None):
    """
    The cubical (2,2)-formula, evaluated on the model of the domain in which `ker` is even.

    INPUT:
    - ker : (K1, K2), generators of the kernel, as points of the domain
    - P   : a point of the domain, or None

    OUTPUT:
    the nine coordinates (a list) of f(P), or of the theta null point of the codomain when P is None.
    The scaling is meaningful only up to a global scalar.
    """
    if P is None:
        squares = excellent_kernel_squares(ker)
    else:
        squares = relative_kernel_squares(ker, P)
    return [sum(sq[i] for sq in squares) for i in range(9)]


class AbelianSurfaceHessianIsogeny(AbelianSurfaceHessianMorphism):
    """
    A (2,2)-isogeny of abelian surfaces in Hessian form, from the cubical (2,2)-formula.

    The codomain is the model with neutral element f(0) (see the module docstring), so f is a
    homomorphism (domain, 0) -> (codomain, f(0)). It is not necessarily the neutral element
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
        - domain: an irreducible abelian surface in even Hessian form
        - kernel: generators (K1, K2) of a maximal isotropic subgroup of domain

        Currently only (2,2)-isogenies, other kernels raise a NotImplementedError.
        """
        if not isinstance(domain, EvenHessianSurface):
            raise NotImplementedError("only implemented for the even model")
        if not domain.is_irreducible():
            raise NotImplementedError("only implemented for irreducible surfaces")
        kernel = [domain(K._coords) for K in kernel]
        if len(kernel) != 2:
            raise NotImplementedError("only (2,2)-kernels with two generators are implemented")
        K1, K2 = kernel
        for K in kernel:
            if K.is_zero() or not (K + K).is_zero():
                raise NotImplementedError("the generators have to be non-zero two-torsion points")
        if K1.same_point(K2):
            raise NotImplementedError("the generators generate a group of order 2")
        if K1.weil_pairing(K2, 2) != 1:
            raise ValueError("the kernel is not isotropic")

        self._domain = domain
        self._base_ring = domain._base_ring
        self._kernel = [K1, K2, K1 + K2]

        # the model H_S of the domain in which the kernel is even
        self._translation_point, self._domain_S, self._kernel_S = self._find_translation()

        # the codomain B of H_S, and the image c of 0 on it
        null_point = cubical_22(self._kernel_S)
        if all(c == 0 for c in null_point):
            # seen exactly when Richelot says the codomain is a product of elliptic curves
            raise NotImplementedError("the formula degenerates, the codomain is probably a product of elliptic curves")
        B = surface_from_zero(null_point, domain._omega)
        assert B is not None, "no theta null point"
        P0 = self._domain_S(domain.zero()._coords)
        c = B(cubical_22(self._kernel_S, P0))
        self._codomain = B.translate_by(c).codomain()

        # the natural zero of the domain is mapped to that of the codomain; without one,
        # it is the neutral element c (translate_by would have kept the natural zero of B)
        nz = domain._natural_zero
        self._codomain._natural_zero = None if nz is None else self(nz)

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

    def kernel(self):
        """
        Return the three non-zero points of the kernel, as points of the domain.
        """
        return list(self._kernel)

    def degree(self):
        """
        Return the degree of `self`.
        """
        return len(self.kernel()) + 1

    def _evaluate(self, P):
        """
        Return the image of the point P of the domain: the formula on the same coordinates, in H_S.
        """
        return self._codomain(cubical_22(self._kernel_S, self._domain_S(P._coords)))

    def _repr_(self):
        """
        String representation.
        """
        n = sqrt(self.degree())
        return f"({n},{n})-isogeny\n domain: " + str(self.domain()) + "\n codomain: " + str(self.codomain())
