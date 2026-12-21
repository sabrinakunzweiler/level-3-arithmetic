"""
Abelian surfaces in Hessian form.
"""

from itertools import product
import sys
sys.path.append(".")
from random import sample

from sage.schemes.generic.morphism import SchemeMorphism
from sage.structure.element import AdditiveGroupElement
#import sage.schemes.projective.projective_space as projective_space
from sage.schemes.projective.projective_space import ProjectiveSpace
from sage.schemes.projective.projective_point import SchemeMorphism_point_projective_ring
from sage.schemes.elliptic_curves.ell_generic import EllipticCurve_generic
from sage.schemes.hyperelliptic_curves.constructor import HyperellipticCurve
from sage.schemes.jacobians.abstract_jacobian import Jacobian_generic
from sage.sets.set import Set
from sage.structure.element import RingElement
from sage.structure.sage_object import SageObject
from sage.matrix.constructor import Matrix
from sage.modules.free_module_element import vector
from sage.schemes.projective.projective_subscheme import AlgebraicScheme_subscheme_projective
from sage.rings.polynomial.polynomial_ring_constructor import PolynomialRing
from sage.all import GF, ZZ, factor, inverse_mod

from hessian_arithmetic_dim1 import EllipticCurveHessianForm

class HessianCore(AlgebraicScheme_subscheme_projective):
    r"""
    Abelian surface in Hessian form, everything that does not depend on the
    choice of neutral element.

    The data (d, h) determines the surface in P^8; the neutral element only
    determines the group law. The group law (zero, addition_matrix, ...) is
    therefore left to the subclasses EvenHessianSurface and OddHessianSurface.

    EXAMPLES:

    """

    def __init__(self, args, omega=None, OO=None, check=True):
        r"""
        Construct an abelian surface in Hessian form


        INPUT:

        - either args = [d,h] with
            - ``d`` -- tuple containing the coefficients (d0 : ... : d4)
            - ``h`` -- tuple containing the coefficients (h0 : ... : h4)
            NOTE: It is not checked that the input defines a p.p. abelian surface.
        - or args =[E1,E2] where E1 and E2 are elliptic curves in Hessian form

        EXAMPLES::

            sage: p = 4*3**3 - 1
            sage: Fp = GF(p**2)
            sage: R.<x> = Fp[]
            sage: omega = (x**2+x+1).roots()[0][0]

        We construct a product surface in Hessian form::

            sage: E0 = EllipticCurve(Fp, [1,0])
            sage: H0 = EllipticCurveHessianForm(E0, omega=omega)
            sage: P0 = E0.lift_x(2)
            sage: E1 = E0.isogeny(P0).codomain()
            sage: H1 = EllipticCurveHessianForm(E1, omega=omega)
            sage: A = AbelianSurfaceHessianForm([H0,H1]); A
            Abelian surface in Even Hessian form with coefficients d = (91*z2 + 12, 29*z2 + 93, 29*z2 + 93, 1, 1), h =  (0, 0, 0, 106, 1) over Finite Field in z2 of size 107^2
        """
        assert len(args) == 2

        # if the input are elliptic curves, we construct the product
        if isinstance(args[0], EllipticCurveHessianForm):
            self._reducible = True
            E1, E2 = args
            self._elliptic_curves = (E1, E2)
            K = E1._base_ring
            assert E1._a == K.one()
            assert E2._a == K.one()
            dE1 = E1._d
            dE2 = E2._d
            self._d = dE1*dE2, dE1, dE2, 1, 1
            self._h = K.zero(), K.zero(), K.zero(), -K.one(), K.one()
            OO = [K.zero(),K.zero(),K.zero(),K.zero(),K.one(),-K.one(),K.zero(),-K.one(),K.one()]
            try:
                omega = E1._omega
            except:
                pass
        #if the input is a Jacobian together with a symplectic basis, we use the inverse of Nasserden's formulae
        # to recover h and d
        # TODO: recover the theta null point
        elif isinstance(args[0], Jacobian_generic):
            J = args[0]
            B = args[1]
            self._h = self._invert_nasserden(J, B)   
            self._d = self._derive_d_from_h()
            K = J.base_ring()
        else:
            self._d = args[0]
            self._h = args[1]
            K = self._d[0].parent()
        d0,d1,d2,d3,d4 = self._d
        h0,h1,h2,h3,h4 = self._h
        #check that d and h are valid inputs
        assert d0*h0 + d1*h1 + d2*h2 + d3*h3 + d4*h4 == 0
        assert h0*(h0**3 + h1**3 + h2**3 + h3**3 + h4**3) + 3*h1*h2*h3*h4 == 0 # h is a point on the burkhardt quartic

        self._base_ring = K
        P8, vars = ProjectiveSpace(8, K, names="X00,X01,X02,X10,X11,X12,X20,X21,X22").objgens()
        X00,X01,X02,X10,X11,X12,X20,X21,X22 = vars
        cubics = [
        d1 * (X00**3 + X01**3 + X02**3 + X10**3 + X11**3 + X12**3 + X20**3 + X21**3 + X22**3) - 3*d0 * (X00*X01*X02 + X10*X11*X12 + X20*X21*X22),
        d2 * (X00**3 + X01**3 + X02**3 + X10**3 + X11**3 + X12**3 + X20**3 + X21**3 + X22**3) - 3*d0 * (X00*X10*X20 + X01*X11*X21 + X02*X12*X22),
        d3 * (X00**3 + X01**3 + X02**3 + X10**3 + X11**3 + X12**3 + X20**3 + X21**3 + X22**3) - 3*d0 * (X01*X12*X20 + X02*X10*X21 + X00*X11*X22),
        d4 * (X00**3 + X01**3 + X02**3 + X10**3 + X11**3 + X12**3 + X20**3 + X21**3 + X22**3) - 3*d0 * (X02*X11*X20 + X00*X12*X21 + X01*X10*X22),
        ]
        self._cubics = cubics
        quadratics = [
            h0*X00**2 + h1*X01*X02 + h2*X10*X20 + h4*X12*X21 + h3*X11*X22,
            h1*X00*X01 + h0*X02**2 + h4*X11*X20 + h3*X10*X21 + h2*X12*X22,
            h0*X01**2 + h1*X00*X02 + h3*X12*X20 + h2*X11*X21 + h4*X10*X22,
            h2*X00*X10 + h4*X02*X11 + h3*X01*X12 + h0*X20**2 + h1*X21*X22,
            h4*X01*X10 + h3*X00*X11 + h2*X02*X12 + h1*X20*X21 + h0*X22**2,
            h3*X02*X10 + h2*X01*X11 + h4*X00*X12 + h0*X21**2 + h1*X20*X22,
            h0*X10**2 + h1*X11*X12 + h2*X00*X20 + h3*X02*X21 + h4*X01*X22,
            h1*X10*X11 + h0*X12**2 + h3*X01*X20 + h4*X00*X21 + h2*X02*X22,
            h0*X11**2 + h1*X10*X12 + h4*X02*X20 + h2*X01*X21 + h3*X00*X22,
        ]
        self._quadratics = quadratics
        self._equations = cubics + quadratics
        if omega:
            self._omega = omega

        #need to set the neutral element
        if OO:
            self._neutral_element = AbelianSurfaceHessianPoint(self, OO, check=check)
        else:
            # TODO: given only [d, h], derive the neutral element
            # KR: can we just take any 2-torsion point that matches the parity?
            # or would there be a natural neutral element even if the surface is given without a Φ: E₁ x E₂ → A
            pass

        AlgebraicScheme_subscheme_projective.__init__(self, P8, cubics+quadratics)


    # "even" or "odd", the parity of the neutral element (None: not chosen yet)
    _parity = None

    def parity(self):
        """
        Return "even" or "odd", the parity of the neutral element of self.
        """
        return self._parity

    def _repr_(self):
        """
        String representation.
        """
        s = "Abelian surface in Hessian form with coefficients "
        if self._parity:
            s = "Abelian surface in " + self._parity.capitalize() + " Hessian form with coefficients "
        s += "d = " + str(self._d)
        s += ", h =  " + str(self._h)
        s += " over " + str(self._base_ring)
        return s

    def __eq__(self, other):
        """
        Same equations and the same neutral element (so also the same parity):
        models of the same surface with another neutral element are different,
        since they have a different group law.

        If one of them has no neutral element yet, only the equations are compared.
        """
        if self is other:
            return True
        if isinstance(other, HessianCore):
            if self._parity != other._parity:
                return False
            O1 = getattr(self, "_neutral_element", None)
            O2 = getattr(other, "_neutral_element", None)
            # compare the coordinates: comparing points would compare the models again
            if O1 is not None and O2 is not None and not O1.same_point(O2):
                return False
        return AlgebraicScheme_subscheme_projective.__eq__(self, other)

    def __ne__(self, other):
        return not self == other

    # defining __eq__ removes the hash, so we put it back
    __hash__ = AlgebraicScheme_subscheme_projective.__hash__

    def _set_omega(self, omega):
        """
        A canonical choice of third root of unity is set.

        This is necessary for some applications, such as cubing.
        It is often already set in the beginning.
        """
        self._omega = omega

    def _segre(self, P1, P2):
        """
        Return the segre embedding of the elliptic curve points P1,P2
        """
        x1,y1,z1 = P1._coords
        x2,y2,z2 = P2._coords
        return x1*x2, x1*y2, x1*z2, y1*x2, y1*y2, y1*z2, z1*x2, z1*y2, z1*z2

    def __call__(self, coords, check=True):
        r"""
        Create a point on self from the coordinates.

        If coords consists of two elliptic curve points, the Segre embedding is computed.
        """
        assert coords != [0, 0, 0, 0, 0, 0, 0, 0, 0]
        if len(coords) == 2:
            coords = self._segre(*coords) # point on the product
        return AbelianSurfaceHessianPoint(self, coords, check=check)
    
    def _derive_d_from_h(self):
        # using equation 5 from Decru & Kunzweiler
        x0, x1, x2, x3, x4 = self._h
        d0 = 4*x0**3 + x1**3 + x2**3 + x3**3 + x4**3
        d1 = 3*(x0*x1**2 + x2*x3*x4)
        d2 = 3*(x0*x2**2 + x1*x3*x4)
        d3 = 3*(x0*x3**2 + x1*x2*x4)
        d4 = 3*(x0*x4**2 + x1*x2*x3)
        return (d0, d1, d2, d3, d4)        

    def zero(self):
        """
        Return the neutral element of self (depends on the model).
        """
        raise NotImplementedError("use EvenHessianSurface or OddHessianSurface")

    def short_zero(self):
        """
        Return the independent coordinates of the neutral element (depends on the model).
        """
        raise NotImplementedError("use EvenHessianSurface or OddHessianSurface")

    def natural_zero(self):
        """
        Return the even origin handed down by the construction (the image of
        (O, O) for a surface coming from E1 x E2), or None if there is none.
        """
        return getattr(self, "_natural_zero", None)

    def is_reducible(self):
        """
        Return `True` if self is the product of two elliptic curves.
        """
        try:
            return self._reducible
        except:
            # check if h is a singular point on the Burkhardt quartic
            h0,h1,h2,h3,h4 = self._h
            gradient = [4*h0**3 + h1**3 + h2**3 + h3**3 + h4**3,
            3*h0*h1**2 + 3*h2*h3*h4,
            3*h0*h2**2 + 3*h1*h3*h4,
            3*h0*h3**2 + 3*h1*h2*h4,
            3*h1*h2*h3 + 3*h0*h4**2]
            self._reducible = all([g == 0 for g in gradient])
            return self._reducible

    def elliptic_curves(self):
        """
        If `self` is a product of elliptic curves E1 x E2, return these elliptic curves.
        """
        try:
            return self._elliptic_curves
        except:
            if not self.is_reducible():
                raise ValueError("The abelian surface is not reducible.")
            d = self._d
            if d[3] != d[4]:
                return self.product_structure_transformation().codomain().elliptic_curves()
                # raise NotImplementedError("We require that the abelian surface is equipped with the product theta structure")
            d1 = d[1]/d[4]
            d2 = d[2]/d[4]
            assert d1*d2 == d[0]/d[4]

            H1 = EllipticCurveHessianForm(d1)
            H2 = EllipticCurveHessianForm(d2)

            self._elliptic_curves = (H1,H2)
            return (H1,H2)


    def is_irreducible(self):
        """
        Return `True` is self is irreducible.
        """
        return not self.is_reducible()

    def kummer_odd(self):
        """
        Return the odd Kummer surface of self.
        """
        return HessianOddKummerSurface(self)

    def kummer_even(self):
        """
        Return the even Kummer surface of self.
        """
        return HessianEvenKummerSurface(self)

    def dual(self):
        return self.canonical_isogeny().codomain()

    def symplectic_transformation(self, a,b,c):
        """
        Compute the symplectic transformation which sends
        The kernel defined by <Q1 + a*P1 + b*P2, Q2 + b*P1 + c*P2>
        to canonical form (Q1',Q2').
        """
        from hessian_morphisms_dim2 import AbelianSurfaceHessianFormHom
        omega = self._omega

        #scalars = (omega**(a+c), omega**c, omega**a, omega**(2*b), omega**b)
        scalars = (1 , omega**(2*a), omega**(2*c), omega**(2*a+b+2*c), omega**(2*a+2*b+2*c) )

        return AbelianSurfaceHessianFormHom(self, scalars, "scaling", check=True)

    def DFT(self):
        """
        Compute the symplectic transformation defined by the DFT transform
        """
        from hessian_morphisms_dim2 import AbelianSurfaceHessianFormHom

        return AbelianSurfaceHessianFormHom(self, [], "DFT")

    def negation(self):
        """
        Define the multiplication by -1 map on self.
        """
        from hessian_morphisms_dim2 import AbelianSurfaceHessianFormHom

        return AbelianSurfaceHessianFormHom(self, [], "negation")

    def isogeny(self, kernel):
        """
        Return the isogeny with the given kernel, as generators of a subgroup of self.

        Currently only (2,2)-isogenies are implemented: kernel = [K1, K2] with K1, K2 generating
        a maximal isotropic subgroup of self[2]. For the (3,3)-isogeny see `canonical_isogeny`.
        """
        from hessian_isogenies_dim2 import AbelianSurfaceHessianIsogeny

        return AbelianSurfaceHessianIsogeny(self, kernel)

    def is_product(self):
        if self.is_irreducible():
            return False
        
        if self._d[3] != self._d[4]:
            return False
        
        return True

    def product_structure_transformation(self):
        """
        If self is reducible, then a transformation to product structure is computed.

        NOTE: This is not necessarily the "easiest" transformation that exists.
        """
        from hessian_morphisms_dim2 import AbelianSurfaceHessianFormCompositeHom

        if not self.is_reducible():
            raise ValueError("The abelian surface is not reducible")

        A = self
        h = A._h
        omega = self._omega
        trafos = []
        #first we reduce to singularities of Type (b)
        if not all([hi!=0 for hi in h]):
            # we need that h is not of the form [0,0,0,-1,1] (or a permutation)
            if sum(h) == 0:
                if h[1] !=0:
                    a,b,c = 1,1,0
                else:
                    a,b,c = 0,1,0
                trafo = A.symplectic_transformation(a,b,c)
                A = trafo.codomain()
                h = A._h
                assert sum(h) != 0
                trafos.append(trafo)
            trafo = A.DFT()
            A = trafo.codomain()
            h = A._h
            assert all([hi!=0 for hi in h])
            trafos.append(trafo)
        #any singularity of type (b) can be transformed to [1,-1,-1,-om^2,-om]
        if h[0] + h[1] == 0:
            a = 0
        elif h[0] + omega*h[1] == 0:
            a = 2
        else:
            a = 1
        if h[0] + h[2] == 0:
            c = 0
        elif h[0] + omega*h[2] == 0:
            c = 2
        else:
            c = 1
        if h[0] + omega**(2*a+2*c+1)*h[3] == 0:
            b = 0
        elif h[0] + omega**(2*a+2*c+2)*h[3] == 0:
            b = 1
        else:
            b = 2
        trafo = A.symplectic_transformation(a,b,c)
        A = trafo.codomain()
        h = A._h
        assert h[0] + h[1] == 0
        assert h[0] + h[2] == 0
        assert h[0] + omega*h[3] == 0
        assert h[0] + omega**2*h[4] == 0
        trafos.append(trafo)
        #
        trafo = A.DFT()
        A = trafo.codomain()
        h = A._h
        assert h[3] + omega*h[4] == 0
        assert h[0] == 0
        trafos.append(trafo)
        #
        trafo = A.symplectic_transformation(0,1,0)
        A = trafo.codomain()
        h = A._h
        d = A._d
        assert d[3] == d[4] #sanity check
        A._neutral_element = A((0, 0, 0, 0, 1, -1, 0, -1, 1))   ## TODO: correct?
        trafos.append(trafo)
        res = AbelianSurfaceHessianFormCompositeHom(trafos)
        
        ## TODO: strange fix here: we can only compute this product structure transform
        # given a "badly" compute self.zero (derived from codomain computation of isogeny)
        # but when we define it as the inverse of the prod struc zero, arithmetic works out
        self._neutral_element = res.inverse()(res.codomain().zero())
        return res
        
    def _curve_GH(self):
        '''
            Formulas from Nasserden's thesis to recover the G, H polynomials
            for a (3,3)-torsion point on Jac(C). The polynomials G and H also define C
        '''
        alphas = self._h
        alpha0 = alphas[0]
        field = alpha0.parent()
        
        R = PolynomialRing(field, 'x')
        x = R.gen(0)

        [a0,a1,a2,a3,a4] = [alpha0] + [field(alpha/2) for alpha in alphas[1:]]        
        
        inv2 = field(2)**-1
        assert 2*inv2 == 1
        
        #from Nasserden's thesis p.57
        G2 =   (( -inv2*a0**3*a2**3 - inv2*a0**3*a4**3 - 8*a1**3*a4**3 ) / a0 *x**3 + (  inv2*3*a0**2*a2**2*a3 - 6*a1**2*a2*a4**2 ) * x**2 + ( -inv2*3*a0**2*a2*a3**2 + 6*a1**2*a3*a4**2 ) * x + ( inv2*a0**2*a3**3 - inv2*a0**2*a4**3 ))

        H2 = x**2 + inv2 * a0 * a2 / ( a1*a4 )*x - inv2 * a0*a3 / (a1 * a4)
        lam2 = ( -8 * a0**3 * a1**3 * a4**6 - 64 * a1**6 * a4**6 ) / a0**2        

        return lam2, H2, G2
    
    def _curve_GH_2(self):
        '''
            Formulas from Nasserden's thesis to recover the G, H polynomials
            for a (3,3)-torsion point on Jac(C). The polynomials G and H also define C
        '''
        alphas = self._h
        alpha0 = alphas[0]
        field = alpha0.parent()
        
        R = PolynomialRing(field, 'x')
        x = R.gen(0)

        [a0,a1,a2,a3,a4] = [alpha0] + [field(alpha/2) for alpha in alphas[1:]]        
        
        inv2 = field(2)**-1
        assert 2*inv2 == 1
        
        #from Nasserden's thesis p.57
        G3 =  (( -inv2 * a0**2 * a2**3 + inv2 * a0**2 * a4**3 ) * x**3
        + (  inv2 * 3 * a0**2 * a2**2 * a3 - 6 * a1**2 * a2 * a4**2) * x**2
        + ( -inv2 * 3 * a0**2 * a2 * a3**2 + 6 * a1**2 * a3 * a4**2 ) * x
        + ( inv2 * a0**3 * a3**3 + inv2 * a0**3 * a4**3 + 8 * a1**3 * a4**3 ) / a0)
        H3 = x**2 - a3/a2 * x - 2 * a1*a4 / (a0 * a2)
        lam3 = a0**4 * a2**3 * a4**3 + 8 * a0 * a1**3 * a2**3 * a4**3

        return lam3, H3, G3
        
    def curve(self):
        '''
            Returns hyperelliptic curve y^2 = f(x) associated to the Hessian
            using the associated G, H polynomials.
        '''
        
        if self.is_reducible():
            return self.elliptic_curves()
        
        lam2, H2, G2 = self._curve_GH_char_2()
        field = lam2.parent()
        C = HyperellipticCurve(lam2*H2**3, G2)
        
        if field.characteristic() == 2:
            return C
        
        lam, H, G = self._curve_GH()
        
        # this model is slightly easier to work with
        C2 = HyperellipticCurve(G**2 + lam*H**3)
        assert C.absolute_igusa_invariants_wamelen() == C2.absolute_igusa_invariants_wamelen()
        
        return C2
    
    def alpha_curve(self):
        alphas = self._h
        alpha0 = alphas[0]
        field = alpha0.parent()
        
        R = PolynomialRing(field, 'x')
        x = R.gen(0)

        [a0,a1,a2,a3,a4] = [field(alpha0)] + [field(alpha/2) for alpha in alphas[1:]]        
        f = (1/field(4)*a0**4*a2**6 + 1/field(2)*a0**4*a2**3*a4**3 + 1/field(4)*a0**4*a4**6 + 8*a0*a1**3*a2**3*a4**3)*x**6  + (-3/field(2)*a0**4*a2**5*a3 - 3/field(2)*a0**4*a2**2*a3*a4**3 + 6*a0**2*a1**2*a2**4*a4**2 - 6*a0**2*a1**2*a2*a4**5 - 24*a0*a1**3*a2**2*a3*a4**3)*x**5 + (15/field(4)*a0**4*a2**4*a3**2 + 3/field(2)*a0**4*a2*a3**2*a4**3 - 6*a0**3*a1*a2**2*a4**4 - 24*a0**2*a1**2*a2**3*a3*a4**2 + 6*a0**2*a1**2*a3*a4**5 + 24*a0*a1**3*a2*a3**2*a4**3 - 12*a1**4*a2**2*a4**4)*x**4 + (-5*a0**4*a2**3*a3**3 - 1/field(2)*a0**4*a2**3*a4**3 - 1/field(2)*a0**4*a3**3*a4**3 + 1/field(2)*a0**4*a4**6 + 12*a0**3*a1*a2*a3*a4**4 + 36*a0**2*a1**2*a2**2*a3**2*a4**2 - 8*a0*a1**3*a2**3*a4**3 - 8*a0*a1**3*a3**3*a4**3 + 8*a0*a1**3*a4**6 + 24*a1**4*a2*a3*a4**4)*x**3 + (15/field(4)*a0**4*a2**2*a3**4 + 3/field(2)*a0**4*a2**2*a3*a4**3 - 6*a0**3*a1*a3**2*a4**4 - 24*a0**2*a1**2*a2*a3**3*a4**2 + 6*a0**2*a1**2*a2*a4**5 + 24*a0*a1**3*a2**2*a3*a4**3 - 12*a1**4*a3**2*a4**4)*x**2 + (-3/field(2)*a0**4*a2*a3**5 - 3/field(2)*a0**4*a2*a3**2*a4**3 + 6*a0**2*a1**2*a3**4*a4**2 - 6*a0**2*a1**2*a3*a4**5 - 24*a0*a1**3*a2*a3**2*a4**3)*x + 1/field(4)*a0**4*a3**6 + 1/field(2)*a0**4*a3**3*a4**3 + 1/field(4)*a0**4*a4**6 + 8*a0*a1**3*a3**3*a4**3
        
        return HyperellipticCurve(f)
    
    def _curve_GH_char_2(self):
        '''
            Returns the polynomials G and H associated to the hyperelliptic curve.
            In general, a hyperelliptic curve y^2 = f(x) whose Jac has rational 3-torsion
            can be written with such a G and H
            
            NOTE: for char 2, we use an older formula, where it is unclear what the associated (3,3)-kernel is
        '''
        alphas = self._h
        alpha0 = alphas[0]
        field = alpha0.parent()
        
        R = PolynomialRing(field, 'x')
        x = R.gen(0)

        [a0,a1,a2,a3,a4] = [alpha/alpha0 for alpha in alphas]
        H = a4*(a2*x**2-a3*x-a1*a4)
        G = ( (a1**3*a4**3 + 3*a1*a2*a3*a4**4 + 2*a2**3*a4**3 + a2**3 + a3**3*a4**3)*x**3
                + (3*a1**2*a2*a4**5 - 3*a2**2*a3*a4**3 + 3*a1**2*a2*a4**2 - 3*a2**2*a3)*x**2
                + (-3*a1**2*a3*a4**5 + 3*a2*a3**2*a4**3 - 3*a1**2*a3*a4**2 + 3*a2*a3**2)*x
                + (-2*a1**3*a4**6 - a1**3*a4**3 + 3*a1*a2*a3*a4**4 + a2**3*a4**3 - a3**3)
            )
        lam = a1**3*a4**6 - 3*a1*a2*a3*a4**4 + a1**3*a4**3 - a2**3*a4**3 - a3**3*a4**3 - 3*a1*a2*a3*a4 - a2**3 - a3**3
        
        return lam, H, G
    
    def jacobian(self):
        # returns a jacobian associated to the Hessian form
        # together with 4 generators T1..T4 of the maximal isotropic (3,3)-subgroup
        # NOTE: these are NOT a symplectic basis of J[3]: by Nasserden Lemma 6.6 the
        # four pencils generate a single isotropic subgroup of size 9, i.e. the
        # (3,3)-kernel (so only two of the four are independent).
        # using the formulas from Nasserden's thesis, appendix
        
        R = PolynomialRing(self._base_ring, 'X')
        X = R.gen(0)
        a0, a1, a2, a3, a4 = self._h
        assert a0 == 1
        HLGs = [[(a1**3*a3*a4**3+a1**2*a2**2*a4**5+a1**2*a2**2*a4**2+2*a1*a2*a3**2*a4**4-a1*a2*a3**2*a4-a2**3*a3+a3**4*a4**3)*X**2+(a1**4*a4**4+2*a1**2*a2*a3*a4**5-a1**2*a2*a3*a4**2+2*a1*a2**3*a4**4+a1*a2**3*a4+2*a1*a3**3*a4**4+a1*a3**3*a4+2*a2**2*a3**2*a4**3+2*a2**2*a3**2)*X+a1**3*a2*a4**3+a1**2*a3**2*a4**5+a1**2*a3**2*a4**2+2*a1*a2**2*a3*a4**4-a1*a2**2*a3*a4+a2**4*a4**3-a2*a3**3,(-a4**3-1)/(a1**6*a4**6-6*a1**4*a2*a3*a4**4-2*a1**3*a2**3*a4**3-2*a1**3*a3**3*a4**3+9*a1**2*a2**2*a3**2*a4**2+6*a1*a2**4*a3*a4+6*a1*a2*a3**4*a4+a2**6+2*a2**3*a3**3+a3**6),(a1**6*a4**6+3*a1**4*a2*a3*a4**7-3*a1**4*a2*a3*a4**4+2*a1**3*a2**3*a4**9+4*a1**3*a2**3*a4**6+3*a1**3*a3**3*a4**6+a1**3*a3**3*a4**3+6*a1**2*a2**2*a3**2*a4**8+3*a1**2*a2**2*a3**2*a4**5+6*a1**2*a2**2*a3**2*a4**2-3*a1*a2**4*a3*a4**4+3*a1*a2**4*a3*a4+6*a1*a2*a3**4*a4**7+a2**6-3*a2**3*a3**3*a4**3-a2**3*a3**3+2*a3**6*a4**6+a3**6*a4**3)/(a1**3*a4**3-3*a1*a2*a3*a4-a2**3-a3**3)*X**3+(3*a1**5*a2*a4**8+3*a1**5*a2*a4**5+6*a1**4*a3**2*a4**7+6*a1**4*a3**2*a4**4+6*a1**3*a2**2*a3*a4**9+6*a1**3*a2**2*a3*a4**6+6*a1**2*a2**4*a4**8+9*a1**2*a2**4*a4**5+3*a1**2*a2**4*a4**2+12*a1**2*a2*a3**3*a4**8+3*a1**2*a2*a3**3*a4**5-9*a1**2*a2*a3**3*a4**2+12*a1*a2**3*a3**2*a4**7+9*a1*a2**3*a3**2*a4**4-3*a1*a2**3*a3**2*a4+6*a1*a3**5*a4**7+6*a1*a3**5*a4**4-3*a2**5*a3*a4**3-3*a2**5*a3+6*a2**2*a3**4*a4**6+9*a2**2*a3**4*a4**3+3*a2**2*a3**4)/(a1**3*a4**3-3*a1*a2*a3*a4-a2**3-a3**3)*X**2+(3*a1**5*a3*a4**8+3*a1**5*a3*a4**5+6*a1**4*a2**2*a4**7+6*a1**4*a2**2*a4**4+6*a1**3*a2*a3**2*a4**9+6*a1**3*a2*a3**2*a4**6+12*a1**2*a2**3*a3*a4**8+3*a1**2*a2**3*a3*a4**5-9*a1**2*a2**3*a3*a4**2+6*a1**2*a3**4*a4**8+9*a1**2*a3**4*a4**5+3*a1**2*a3**4*a4**2+6*a1*a2**5*a4**7+6*a1*a2**5*a4**4+12*a1*a2**2*a3**3*a4**7+9*a1*a2**2*a3**3*a4**4-3*a1*a2**2*a3**3*a4+6*a2**4*a3**2*a4**6+9*a2**4*a3**2*a4**3+3*a2**4*a3**2-3*a2*a3**5*a4**3-3*a2*a3**5)/(a1**3*a4**3-3*a1*a2*a3*a4-a2**3-a3**3)*X+(a1**6*a4**6+3*a1**4*a2*a3*a4**7-3*a1**4*a2*a3*a4**4+3*a1**3*a2**3*a4**6+a1**3*a2**3*a4**3+2*a1**3*a3**3*a4**9+4*a1**3*a3**3*a4**6+6*a1**2*a2**2*a3**2*a4**8+3*a1**2*a2**2*a3**2*a4**5+6*a1**2*a2**2*a3**2*a4**2+6*a1*a2**4*a3*a4**7-3*a1*a2*a3**4*a4**4+3*a1*a2*a3**4*a4+2*a2**6*a4**6+a2**6*a4**3-3*a2**3*a3**3*a4**3-a2**3*a3**3+a3**6)/(a1**3*a4**3-3*a1*a2*a3*a4-a2**3-a3**3)],[a1*a4*X**2+a2*X-a3,-a1**3*a4**9-a1**3*a4**6+3*a1*a2*a3*a4**7+3*a1*a2*a3*a4**4+a2**3*a4**6+a2**3*a4**3+a3**3*a4**6+a3**3*a4**3,(2*a1**3*a4**6+a1**3*a4**3-3*a1*a2*a3*a4**4+a2**3-a3**3*a4**3)*X**3+(3*a1**2*a2*a4**5+3*a1**2*a2*a4**2-3*a2**2*a3*a4**3-3*a2**2*a3)*X**2+(-3*a1**2*a3*a4**5-3*a1**2*a3*a4**2+3*a2*a3**2*a4**3+3*a2*a3**2)*X-a1**3*a4**3-3*a1*a2*a3*a4**4-a2**3*a4**3-2*a3**3*a4**3-a3**3],[a2*X**2-a3*X-a1*a4,a1**3*a4**9+a1**3*a4**6-3*a1*a2*a3*a4**7-3*a1*a2*a3*a4**4-a2**3*a4**6-a2**3*a4**3-a3**3*a4**6-a3**3*a4**3,(a1**3*a4**3+3*a1*a2*a3*a4**4+2*a2**3*a4**3+a2**3+a3**3*a4**3)*X**3+(3*a1**2*a2*a4**5+3*a1**2*a2*a4**2-3*a2**2*a3*a4**3-3*a2**2*a3)*X**2+(-3*a1**2*a3*a4**5-3*a1**2*a3*a4**2+3*a2*a3**2*a4**3+3*a2*a3**2)*X-2*a1**3*a4**6-a1**3*a4**3+3*a1*a2*a3*a4**4+a2**3*a4**3-a3**3],[(a1*a2**2*a4**3+a1*a2**2)*X**2+(a1**3*a4**2+a1*a2*a3*a4**3-2*a1*a2*a3+a2**3*a4**2+a3**3*a4**2)*X+a1*a3**2*a4**3+a1*a3**2,(-a1**3*a4**3+3*a1*a2*a3*a4+a2**3+a3**3)/(a1**6+6*a1**4*a2*a3*a4+2*a1**3*a2**3+2*a1**3*a3**3+9*a1**2*a2**2*a3**2*a4**2+6*a1*a2**4*a3*a4+6*a1*a2*a3**4*a4+a2**6+2*a2**3*a3**3+a3**6),(a1**6*a4**3+6*a1**4*a2*a3*a4**4+2*a1**3*a2**3*a4**6+5*a1**3*a2**3*a4**3+a1**3*a2**3+2*a1**3*a3**3*a4**3+9*a1**2*a2**2*a3**2*a4**5+3*a1*a2**4*a3*a4**4-3*a1*a2**4*a3*a4+6*a1*a2*a3**4*a4**4-a2**6+a2**3*a3**3*a4**3-a2**3*a3**3+a3**6*a4**3)/(a1**3+3*a1*a2*a3*a4+a2**3+a3**3)*X**3+(3*a1**5*a2*a4**5+3*a1**5*a2*a4**2+3*a1**3*a2**2*a3*a4**6-3*a1**3*a2**2*a3+3*a1**2*a2**4*a4**5+3*a1**2*a2**4*a4**2+3*a1**2*a2*a3**3*a4**5+3*a1**2*a2*a3**3*a4**2+9*a1*a2**3*a3**2*a4**4+9*a1*a2**3*a3**2*a4+3*a2**5*a3*a4**3+3*a2**5*a3+3*a2**2*a3**4*a4**3+3*a2**2*a3**4)/(a1**3+3*a1*a2*a3*a4+a2**3+a3**3)*X**2+(-3*a1**5*a3*a4**5-3*a1**5*a3*a4**2-3*a1**3*a2*a3**2*a4**6+3*a1**3*a2*a3**2-3*a1**2*a2**3*a3*a4**5-3*a1**2*a2**3*a3*a4**2-3*a1**2*a3**4*a4**5-3*a1**2*a3**4*a4**2-9*a1*a2**2*a3**3*a4**4-9*a1*a2**2*a3**3*a4-3*a2**4*a3**2*a4**3-3*a2**4*a3**2-3*a2*a3**5*a4**3-3*a2*a3**5)/(a1**3+3*a1*a2*a3*a4+a2**3+a3**3)*X+(-a1**6*a4**3-6*a1**4*a2*a3*a4**4-2*a1**3*a2**3*a4**3-2*a1**3*a3**3*a4**6-5*a1**3*a3**3*a4**3-a1**3*a3**3-9*a1**2*a2**2*a3**2*a4**5-6*a1*a2**4*a3*a4**4-3*a1*a2*a3**4*a4**4+3*a1*a2*a3**4*a4-a2**6*a4**3-a2**3*a3**3*a4**3+a2**3*a3**3+a3**6)/(a1**3+3*a1*a2*a3*a4+a2**3+a3**3)]]
        FF = [ G**2 + 4*λ*H**3 for (H, λ, G) in HLGs ]
        assert len(Set(FF)) == 1

        C = HyperellipticCurve(FF[0])
        J = C.jacobian()

        # Sage >= 10.9 (rewritten hyperelliptic Jacobians) requires reduced Mumford
        # representatives: _cantor_composition_generic asserts deg(v) < deg(u), so the
        # old J(H, G) with deg G = 3 > deg H = 2 raises on the first arithmetic op.
        # Reducing G mod H shifts the class by 2-torsion (the point then has order 6),
        # so take the 3-part with 4*; for a genuine 3-torsion point 4*P == P anyway,
        # which is all the old "4*K1 gives a nicer representation" trick ever did.
        P1, P2, Q1, Q2 = [ 4*J(H, G % H) for (H, λ, G) in HLGs ]
        B = (P1, P2, Q1, Q2)
        for P in B:
            assert 3*P == J(0)
        
        return J, B
    
    def jacobian_old(self):
        # TODO: clean up? might be useful if the new method fails
        # returns the Jacobian together with the (3,3)-kernel
        lam1, H1, G1 = self._curve_GH()
        lam2, H2, G2 = self._curve_GH_2()
        
        C = self.curve()
        J = C.jacobian()
        
        K1 = J(H1, G1)          # sage trick: 4*K1 gives nicer representation
        K2 = J(H2, G2)          # sage trick: 4*K2 gives nicer representation
        assert 3*K1 == J(0)
        assert 3*K2 == J(0)
        
        assert Set([ a*K1 + b*K2 for a in range(3) for b in range(3) ]).cardinality() == 9
        #TODO verify trivial pairing
        
        kernel = [K1, K2]
        return J, kernel
    
    def _invert_nasserden(self, J, B):
        # inverts the formula in self.jacobian() to derive the Jacobian and (P1, P2, Q1, Q2)
        # hence, takes a basis (P1, P2, Q1, Q2), derives the pencils H, λ, G such that y^2 = G^2 + 4λH^3
        # and from this derives h1 up to h4, assuming h0 = 1
        # this gives 9 possible values for h, we take a random one
        
        assert len(B) == 4
        for P in B:
            assert 3*P == J(0)
        
        # TODO: verify basis is symplectic
        P1, P2, Q1, Q2 = [ 4*P for P in B]  # this resolves reducibility issues in the points
        
        field = J.base_ring()
        K = PolynomialRing(field, 'X')
        X = K.gen(0)
        FF = -J.curve().defining_polynomial()(X, 0, 1)       

        def _poly_match(f, g):
            # helper function to get the right coefficients to match for equations in terms of polynomials
            # e.g given f = Σ a_i X^i and g = Σ b_i X^i returns a list [ a_i - b_i ]
            fc = f.coefficients()
            gc = g.coefficients()
            assert len(fc) == len(gc)
            return [ fc[i] - gc[i] for i in range(len(fc))]
                
        def _get_pencil(P):
            J = P.scheme()
            field = J.base_ring()
            K = PolynomialRing(field, 'X')
            X = K.gen(0)
            FF = -J.curve().defining_polynomial()(X, 0, 1)      
        
            # helper function to get pencil (H, λ, G) from a three-torsion point
            assert 3*P == J(0)
            a, b = P
            
            R = PolynomialRing(field, 'c0,c1,lam')
            c0, c1, lam = R.gens()      
            
            R2 = PolynomialRing(R, 'X')
            X = R2.gen(0)

            FF = R2(FF)

            GG = R2(b) + R2(a)*(c1*X + c0)
            LHS = GG**2
            RHS = FF - 4*lam*R2(a)**3

            eqs = _poly_match(LHS, RHS)
            I = R.ideal(eqs)
            V = I.variety()
            lam = V[0][lam]
            c0 = V[0][c0]
            c1 = V[0][c1]
            GG = R2(b) + R2(a)*(c1*X + c0)
            HH = R2(a)
            assert FF == GG**2 + 4*lam*HH**3
            return (HH, lam, GG)

        
        # first, we get the pencils for our basis
        pencils = [ _get_pencil(P) for P in (P1, P2, Q1, Q2) ]

        for (H, λ, G) in pencils:
            assert FF == G**2 + 4*λ*H**3
        
        #then, we use Groebner bases to see if there's a matching h
        RR = PolynomialRing(field, 'a1,a2,a3,a4')
        a1, a2, a3, a4 = RR.gens()         
        RRR = PolynomialRing(RR, 'X')
        X = RRR.gen(0)
        
        pencils = [[ RRR(ff) for ff in HLG ] for HLG in pencils ]
        
        # as our pencils derive the H polynomials with leading coefficient 1, we turn Nasserden's formulas monic
        HLGs = [[(a1**3*a3*a4**3+a1**2*a2**2*a4**5+a1**2*a2**2*a4**2+2*a1*a2*a3**2*a4**4-a1*a2*a3**2*a4-a2**3*a3+a3**4*a4**3)*X**2+(a1**4*a4**4+2*a1**2*a2*a3*a4**5-a1**2*a2*a3*a4**2+2*a1*a2**3*a4**4+a1*a2**3*a4+2*a1*a3**3*a4**4+a1*a3**3*a4+2*a2**2*a3**2*a4**3+2*a2**2*a3**2)*X+a1**3*a2*a4**3+a1**2*a3**2*a4**5+a1**2*a3**2*a4**2+2*a1*a2**2*a3*a4**4-a1*a2**2*a3*a4+a2**4*a4**3-a2*a3**3,(-a4**3-1)/(a1**6*a4**6-6*a1**4*a2*a3*a4**4-2*a1**3*a2**3*a4**3-2*a1**3*a3**3*a4**3+9*a1**2*a2**2*a3**2*a4**2+6*a1*a2**4*a3*a4+6*a1*a2*a3**4*a4+a2**6+2*a2**3*a3**3+a3**6),(a1**6*a4**6+3*a1**4*a2*a3*a4**7-3*a1**4*a2*a3*a4**4+2*a1**3*a2**3*a4**9+4*a1**3*a2**3*a4**6+3*a1**3*a3**3*a4**6+a1**3*a3**3*a4**3+6*a1**2*a2**2*a3**2*a4**8+3*a1**2*a2**2*a3**2*a4**5+6*a1**2*a2**2*a3**2*a4**2-3*a1*a2**4*a3*a4**4+3*a1*a2**4*a3*a4+6*a1*a2*a3**4*a4**7+a2**6-3*a2**3*a3**3*a4**3-a2**3*a3**3+2*a3**6*a4**6+a3**6*a4**3)/(a1**3*a4**3-3*a1*a2*a3*a4-a2**3-a3**3)*X**3+(3*a1**5*a2*a4**8+3*a1**5*a2*a4**5+6*a1**4*a3**2*a4**7+6*a1**4*a3**2*a4**4+6*a1**3*a2**2*a3*a4**9+6*a1**3*a2**2*a3*a4**6+6*a1**2*a2**4*a4**8+9*a1**2*a2**4*a4**5+3*a1**2*a2**4*a4**2+12*a1**2*a2*a3**3*a4**8+3*a1**2*a2*a3**3*a4**5-9*a1**2*a2*a3**3*a4**2+12*a1*a2**3*a3**2*a4**7+9*a1*a2**3*a3**2*a4**4-3*a1*a2**3*a3**2*a4+6*a1*a3**5*a4**7+6*a1*a3**5*a4**4-3*a2**5*a3*a4**3-3*a2**5*a3+6*a2**2*a3**4*a4**6+9*a2**2*a3**4*a4**3+3*a2**2*a3**4)/(a1**3*a4**3-3*a1*a2*a3*a4-a2**3-a3**3)*X**2+(3*a1**5*a3*a4**8+3*a1**5*a3*a4**5+6*a1**4*a2**2*a4**7+6*a1**4*a2**2*a4**4+6*a1**3*a2*a3**2*a4**9+6*a1**3*a2*a3**2*a4**6+12*a1**2*a2**3*a3*a4**8+3*a1**2*a2**3*a3*a4**5-9*a1**2*a2**3*a3*a4**2+6*a1**2*a3**4*a4**8+9*a1**2*a3**4*a4**5+3*a1**2*a3**4*a4**2+6*a1*a2**5*a4**7+6*a1*a2**5*a4**4+12*a1*a2**2*a3**3*a4**7+9*a1*a2**2*a3**3*a4**4-3*a1*a2**2*a3**3*a4+6*a2**4*a3**2*a4**6+9*a2**4*a3**2*a4**3+3*a2**4*a3**2-3*a2*a3**5*a4**3-3*a2*a3**5)/(a1**3*a4**3-3*a1*a2*a3*a4-a2**3-a3**3)*X+(a1**6*a4**6+3*a1**4*a2*a3*a4**7-3*a1**4*a2*a3*a4**4+3*a1**3*a2**3*a4**6+a1**3*a2**3*a4**3+2*a1**3*a3**3*a4**9+4*a1**3*a3**3*a4**6+6*a1**2*a2**2*a3**2*a4**8+3*a1**2*a2**2*a3**2*a4**5+6*a1**2*a2**2*a3**2*a4**2+6*a1*a2**4*a3*a4**7-3*a1*a2*a3**4*a4**4+3*a1*a2*a3**4*a4+2*a2**6*a4**6+a2**6*a4**3-3*a2**3*a3**3*a4**3-a2**3*a3**3+a3**6)/(a1**3*a4**3-3*a1*a2*a3*a4-a2**3-a3**3)],[a1*a4*X**2+a2*X-a3,-a1**3*a4**9-a1**3*a4**6+3*a1*a2*a3*a4**7+3*a1*a2*a3*a4**4+a2**3*a4**6+a2**3*a4**3+a3**3*a4**6+a3**3*a4**3,(2*a1**3*a4**6+a1**3*a4**3-3*a1*a2*a3*a4**4+a2**3-a3**3*a4**3)*X**3+(3*a1**2*a2*a4**5+3*a1**2*a2*a4**2-3*a2**2*a3*a4**3-3*a2**2*a3)*X**2+(-3*a1**2*a3*a4**5-3*a1**2*a3*a4**2+3*a2*a3**2*a4**3+3*a2*a3**2)*X-a1**3*a4**3-3*a1*a2*a3*a4**4-a2**3*a4**3-2*a3**3*a4**3-a3**3],[a2*X**2-a3*X-a1*a4,a1**3*a4**9+a1**3*a4**6-3*a1*a2*a3*a4**7-3*a1*a2*a3*a4**4-a2**3*a4**6-a2**3*a4**3-a3**3*a4**6-a3**3*a4**3,(a1**3*a4**3+3*a1*a2*a3*a4**4+2*a2**3*a4**3+a2**3+a3**3*a4**3)*X**3+(3*a1**2*a2*a4**5+3*a1**2*a2*a4**2-3*a2**2*a3*a4**3-3*a2**2*a3)*X**2+(-3*a1**2*a3*a4**5-3*a1**2*a3*a4**2+3*a2*a3**2*a4**3+3*a2*a3**2)*X-2*a1**3*a4**6-a1**3*a4**3+3*a1*a2*a3*a4**4+a2**3*a4**3-a3**3],[(a1*a2**2*a4**3+a1*a2**2)*X**2+(a1**3*a4**2+a1*a2*a3*a4**3-2*a1*a2*a3+a2**3*a4**2+a3**3*a4**2)*X+a1*a3**2*a4**3+a1*a3**2,(-a1**3*a4**3+3*a1*a2*a3*a4+a2**3+a3**3)/(a1**6+6*a1**4*a2*a3*a4+2*a1**3*a2**3+2*a1**3*a3**3+9*a1**2*a2**2*a3**2*a4**2+6*a1*a2**4*a3*a4+6*a1*a2*a3**4*a4+a2**6+2*a2**3*a3**3+a3**6),(a1**6*a4**3+6*a1**4*a2*a3*a4**4+2*a1**3*a2**3*a4**6+5*a1**3*a2**3*a4**3+a1**3*a2**3+2*a1**3*a3**3*a4**3+9*a1**2*a2**2*a3**2*a4**5+3*a1*a2**4*a3*a4**4-3*a1*a2**4*a3*a4+6*a1*a2*a3**4*a4**4-a2**6+a2**3*a3**3*a4**3-a2**3*a3**3+a3**6*a4**3)/(a1**3+3*a1*a2*a3*a4+a2**3+a3**3)*X**3+(3*a1**5*a2*a4**5+3*a1**5*a2*a4**2+3*a1**3*a2**2*a3*a4**6-3*a1**3*a2**2*a3+3*a1**2*a2**4*a4**5+3*a1**2*a2**4*a4**2+3*a1**2*a2*a3**3*a4**5+3*a1**2*a2*a3**3*a4**2+9*a1*a2**3*a3**2*a4**4+9*a1*a2**3*a3**2*a4+3*a2**5*a3*a4**3+3*a2**5*a3+3*a2**2*a3**4*a4**3+3*a2**2*a3**4)/(a1**3+3*a1*a2*a3*a4+a2**3+a3**3)*X**2+(-3*a1**5*a3*a4**5-3*a1**5*a3*a4**2-3*a1**3*a2*a3**2*a4**6+3*a1**3*a2*a3**2-3*a1**2*a2**3*a3*a4**5-3*a1**2*a2**3*a3*a4**2-3*a1**2*a3**4*a4**5-3*a1**2*a3**4*a4**2-9*a1*a2**2*a3**3*a4**4-9*a1*a2**2*a3**3*a4-3*a2**4*a3**2*a4**3-3*a2**4*a3**2-3*a2*a3**5*a4**3-3*a2*a3**5)/(a1**3+3*a1*a2*a3*a4+a2**3+a3**3)*X+(-a1**6*a4**3-6*a1**4*a2*a3*a4**4-2*a1**3*a2**3*a4**3-2*a1**3*a3**3*a4**6-5*a1**3*a3**3*a4**3-a1**3*a3**3-9*a1**2*a2**2*a3**2*a4**5-6*a1*a2**4*a3*a4**4-3*a1*a2*a3**4*a4**4+3*a1*a2*a3**4*a4-a2**6*a4**3-a2**3*a3**3*a4**3+a2**3*a3**3+a3**6)/(a1**3+3*a1*a2*a3*a4+a2**3+a3**3)]]
        mHLGs = []
        for (H, λ, G) in HLGs:
            α = H.leading_coefficient()
            mHLGs.append((H/α, λ*α**3, G))        

        # we then set up our equations and clear denominators
        eqs = []
        for i in range(4):
            # match H parts
            Hi = mHLGs[i][0]
            evi = pencils[i][0]
            eqs += _poly_match( Hi, evi )
            
            # match λ parts
            λi = mHLGs[i][1]
            evi = pencils[i][1]
            eqs += [λi - evi]
            
            # match G parts
            Gi = mHLGs[i][2]
            evi = pencils[i][2]
            eqs += _poly_match( Gi, evi )
            
        for i in range(len(eqs)):
            if eqs[i].denominator() != 1:
                eqs[i] *= eqs[i].denominator()
            
            eqs[i] = RR(eqs[i])
        
        # groebner basis to get h ∈ V as matching solutions    
        I = RR.ideal(eqs)
        V = I.variety()
        assert len(V) == 9

        # we simply take a random one to return
        h = V[0]
        return (field(1), h[a1], h[a2], h[a3], h[a4])
        

    def igusa_clebsch_invariants(self):
        C = self.curve()
        return C.igusa_clebsch_invariants()
    
    def absolute_invariants(self):
        if self.is_irreducible():
            C = self.curve()
            return C.absolute_igusa_invariants_kohel()
        
        E1, E2 = self.elliptic_curves()
        j1 = E1.j_invariant()
        j2 = E2.j_invariant()
        if j2 < j1:
            j1, j2 = j2, j1
        return (j1, j2)

    def random_point(self):
        """
        Return a random point on the surface.
        """
        if self.is_irreducible():
            Q = None
            try:
                K = self._kummer_odd
            except:
                self._kummer_odd = self.kummer_odd()
                K = self._kummer_odd
                
            while Q is None:
                P = K.random_point()
                Q = P.lift(all_solutions=True)
            res = sample(Q, 1)[0]
            assert tuple(res) != (0,0,0,0,0,0,0,0,0) 
            return res

        # otherwise, simply sample on the elliptic curves and send to the hessian
        if self.is_reducible() and self._d[3] == self._d[4]:
            E1, E2 = self.elliptic_curves()    
            P1 = E1.random_point()
            P2 = E2.random_point()
            return self(self._segre(P1, P2))
            
        # TODO: save these structures to speed up sampling random points
        isom = self.product_structure_transformation()
        H_tmp = isom.codomain()
        R = H_tmp.random_point()
        return isom.inverse()(R)

    def addition_matrix(self):
        """
        Return the matrix defining the addition law (depends on the model).
        """
        raise NotImplementedError("use EvenHessianSurface or OddHessianSurface")

    def _raw_add(self, P, Q):
        """
        The addition law F(P, Q) on the affine lifts (depends on the model).
        """
        raise NotImplementedError("use EvenHessianSurface or OddHessianSurface")

    def _new_surface(self, args, omega=None):
        """
        Construct a new surface of the same model as self, e.g. the codomain of
        an isogeny.
        """
        raise NotImplementedError("use EvenHessianSurface or OddHessianSurface")

    def _even_model(self):
        """
        Return an even model of the same surface: self, or the one self came from.
        """
        raise NotImplementedError("use EvenHessianSurface or OddHessianSurface")

    def odd_two_torsion_points(self):
        """
        Return the odd two-torsion points of self that are defined over the base field.

        The negation permutes the coordinates, so the two-torsion points are the
        points of the surface that it fixes. The odd ones are in the (-1)-eigenspace

            (0 : t1 : -t1 : t2 : t3 : t4 : -t2 : -t4 : -t3),

        where the surface is a finite set of points that we solve for.
        """
        # on a product, x00 = 0 does not mean that the point is odd
        assert self.is_irreducible()
        K = self._base_ring
        R = PolynomialRing(K, "t", 4)
        t = R.gens()
        X = (0, t[0], -t[0], t[1], t[2], t[3], -t[1], -t[3], -t[2])
        eqs = [e for e in [eq(X) for eq in self._equations] if e != 0]

        # scale the first nonzero t_j to 1, and solve in the remaining variables
        points = []
        for j in range(4):
            n = 3 - j
            if n == 0:
                if all(e(0, 0, 0, 1) == 0 for e in eqs):
                    points.append([0, 0, 0, 1])
                continue
            Rj = PolynomialRing(K, "u", n)
            phi = R.hom([Rj(0)]*j + [Rj(1)] + list(Rj.gens()), Rj)
            for sol in Rj.ideal([phi(e) for e in eqs]).variety(K):
                points.append([0]*j + [1] + [sol[u] for u in Rj.gens()])
        return [self((0, a, -a, b, c, d, -b, -d, -c)) for a, b, c, d in points]

    def even_two_torsion_points(self):
        """
        Return the even two-torsion points of self that are defined over the base field.

        The negation permutes the coordinates, so the two-torsion points are the
        points of the surface that it fixes. The even ones are in the (+1)-eigenspace

            (z0 : z1 : z1 : z2 : z3 : z4 : z2 : z4 : z3),

        where the surface is a finite set of points that we solve for.
        There are 10 of them if they are all defined over the base field.
        """
        assert self.is_irreducible()
        K = self._base_ring
        R = PolynomialRing(K, "z", 5)
        z = R.gens()
        X = (z[0], z[1], z[1], z[2], z[3], z[4], z[2], z[4], z[3])
        eqs = [e for e in [eq(X) for eq in self._equations] if e != 0]

        # scale the first nonzero z_j to 1, and solve in the remaining variables
        points = []
        for j in range(5):
            n = 4 - j
            if n == 0:
                if all(e(0, 0, 0, 0, 1) == 0 for e in eqs):
                    points.append([0, 0, 0, 0, 1])
                continue
            Rj = PolynomialRing(K, "u", n)
            phi = R.hom([Rj(0)]*j + [Rj(1)] + list(Rj.gens()), Rj)
            for sol in Rj.ideal([phi(e) for e in eqs]).variety(K):
                points.append([0]*j + [1] + [sol[u] for u in Rj.gens()])
        return [self((a, b, b, c, d, e, c, e, d)) for a, b, c, d, e in points]

    def to_odd(self, T):
        """
        Return the odd model of the same surface, whose neutral element is the
        odd two-torsion point T. Only the group law changes, not the equations.

        This works from an even and from an odd model: being two-torsion does
        not depend on the neutral element, which is itself two-torsion.

        The morphism self -> odd model is self.translate_by(T).
        """
        assert self.is_irreducible()
        assert T._coords[0] == 0, "T is not an odd two-torsion point"
        return self.translate_by(T).codomain()

    def to_even(self, S=None):
        """
        Return the even model of the same surface, whose neutral element is the
        even two-torsion point S. By default S is the natural zero.
        The natural zero is kept, also when S is a different even point.

        The morphism self -> even model is self.translate_by(S).
        """
        if S is None:
            S = self.natural_zero()
        if S is None:
            raise ValueError("no natural zero, so S has to be given")
        assert S._coords[0] != 0, "S is not an even two-torsion point"
        return self.translate_by(S).codomain()

    def translate_by(self, Q):
        """
        Return the translation P -> P + Q for a two-torsion point Q, as a morphism
        from self to the model of the same surface with neutral element Q
        (an AbelianSurfaceHessianTranslation). The codomain is odd or even
        according to Q; it is what to_odd / to_even return.
        """
        from hessian_morphisms_dim2 import AbelianSurfaceHessianTranslation
        return AbelianSurfaceHessianTranslation(self, Q)

    def _cubical_s_form(self):
        """
        The linear form s (as a vector of 9 coefficients) such that, on affine
        lifts, the addition law satisfies F(P~, Q~) = s(P-Q~) * (P+Q~)_cubical.

        It is determined by F(R~, 0~) = s(R~) * R~, and fitted here by linear
        algebra on random points (each point is also checked for this
        proportionality). See the cubical arithmetic section of
        AbelianSurfaceHessianPoint.
        """
        try:
            return self._s_form
        except AttributeError:
            pass
        K = self._base_ring
        O = self.zero()
        rows, vals = [], []
        while not rows or Matrix(K, rows).rank() < 9:
            R = self.random_point()
            f, r = R._raw_add(O), R._coords
            ratios = {f[i] / r[i] for i in range(9) if r[i] != 0}
            if len(ratios) != 1:
                raise ValueError("F(R, 0) is not proportional to R")
            rows.append(list(r))
            vals.append(ratios.pop())
        s = Matrix(K, rows).solve_right(vector(K, vals))
        assert Matrix(K, rows) * s == vector(K, vals)
        self._s_form = s
        return s

    def _s_coefficient(self):
        """
        Return the scalar c with s(X) = c * X00 (depends on the model).
        """
        raise NotImplementedError("use EvenHessianSurface or OddHessianSurface")

    def _cubical_s(self, P):
        """
        Evaluate the linear form s at the lift P~.

        On non-product surfaces this uses the closed form
        :meth:`_s_coefficient`, s(P~) = c(t) * X00(P~). On products (where
        the addition law is the explicit Segre formula), or if the closed form
        fails a cheap consistency check, it falls back to the fitted form
        :meth:`_cubical_s_form`.
        """
        if not self.is_product():
            try:
                c = self._conj_c_checked
            except AttributeError:
                c = self._s_coefficient()
                # cheap check: F(0~, 0~) = s(0~) * 0~ = c * t0 * 0~
                O = self.zero()
                F00 = O._raw_add(O)
                if c == 0 or F00 != [c * O._coords[0] * x for x in O._coords]:
                    c = None
                self._conj_c_checked = c
            if c is not None:
                return c * P._coords[0]
        return self._cubical_s_form() * vector(self._base_ring, P._coords)

    def canonical_basis(self):
        """
            returns the canonical basis P1, P2, Q1, Q2
            with respect to which the hessian is defined
        """
        try:
            return self._canonical_basis
        except:
            Z = self._neutral_element
            self._canonical_basis = (Z._add_P1(), Z._add_P2(), Z._add_Q1(), Z._add_Q2())
            return self._canonical_basis
    
    def three_torsion(self):
        three_tors = []
        for a, b, c, d in product(range(3), repeat=4):
            P = self.zero()._add_three_torsion(a, b, c, d)
            P = P.normalize()
            three_tors.append(P)

        return three_tors
    
    def _nine_torsion(self):
        p = self._base_ring.characteristic()
        
        kill = (p + 1) // 9
        while True:
            R = kill*self.random_point()
            if not (3*R).is_zero() and (9*R).is_zero():
                break
        
        return R
    
    def covering_basis(self):
        """
            returns a basis for the nine torsion R1, R2, S1, S2
            above P1, P2, Q1, Q2, assuming rational nine torsion is available
        """
        
        try:
            return self._covering_basis
        except:
            p = self._base_ring.characteristic()
            
            if not ((p+1)*self.random_point()).is_zero():
                # very rarely, this random point check fails, so we do it twice
                if not ((p+1)*self.random_point()).is_zero():
                    raise NotImplementedError("we assume exponent p+1 for the group structure")
                
            P1, P2, Q1, Q2 = self.canonical_basis()
            omega = self._omega
        
            F3 = GF(3)

            def _dlog3(v):
                if v == 1:     return F3(0)
                if v == omega: return F3(1)
                return F3(2)

            def _profile_vec(Q):
                return vector(F3, [_dlog3(v) for v in Q.tate_profile(self.canonical_basis(), 3)])

            # Sample random points until their profile matrix has rank 4 over GF(3)
            basis_pts = []
            M_rows = []

            while len(basis_pts) < 4:
                Q = self.random_point()
                v = _profile_vec(Q)
                if Matrix(F3, M_rows + [list(v)]).rank() > len(basis_pts):
                    basis_pts.append(Q)
                    M_rows.append(list(v))

            M = Matrix(F3, M_rows)

            # Solve all four targets go
            # (profiles in the orientation of tate_profile, which agrees with Sage)
            targets = Matrix(F3, [[0, 0, 2, 0],                 # corresponds to P1
                                  [0, 0, 0, 2],                 # corresponds to P2
                                  [1, 0, 0, 0],                 # corresponds to Q1
                                  [0, 1, 0, 0]])                # corresponds to Q2
            all_coeffs = M.solve_left(targets)

            # now take the correct linear combinations to find actual points above our targets
            def _find_above(coeffs):
                R = self.zero()
                for i in range(4):
                    if coeffs[i] != 0:
                        R = R + ZZ(coeffs[i]) * basis_pts[i]
                return R

            R1 = _find_above(all_coeffs[0])
            R2 = _find_above(all_coeffs[1])
            S1 = _find_above(all_coeffs[2])
            S2 = _find_above(all_coeffs[3])
            
            R1 = ((p+1) // 9) * R1
            R2 = ((p+1) // 9) * R2
            S1 = ((p+1) // 9) * S1
            S2 = ((p+1) // 9) * S2
            
            assert 3*R1 == P1
            assert 3*R2 == P2
            assert 3*S1 == Q1
            assert 3*S2 == Q2
            
            self._covering_basis = (R1, R2, S1, S2)
            return self._covering_basis
        
    def set_covering_basis(self, basis):
        R1, R2, S1, S2 = basis
        P1, P2, Q1, Q2 = self.canonical_basis()
        if 3*R1 == P1  and 3*R2 == P2 and 3*S1 == Q1 and 3*S2 == Q2:
            self._covering_basis = (R1, R2, S1, S2)
            return True
        
        return False
    
    def sample_above(self, P):
        """
        Return a point R on self satisfying ``((p+1) // 3) * R == P``,
        where P is one of the canonical 3-torsion basis elements
        ``(P1, P2, Q1, Q2)`` returned by :meth:`canonical_basis`.

        The algorithm builds a rank-4 basis of random points whose Tate
        profiles span `(Z/3Z)^4`, then takes the unique linear combination
        whose profile matches the one that characterises points above P::

            above P1  <->  [1,    1, om^2,  1]   (log: [0, 0, 2, 0])
            above P2  <->  [1,    1,  1, om^2]   (log: [0, 0, 0, 2])
            above Q1  <->  [om,   1,  1,    1]   (log: [1, 0, 0, 0])
            above Q2  <->  [1,   om,  1,    1]   (log: [0, 1, 0, 0])

        (profiles as returned by ``tate_profile(canonical_basis(), 3)``,
        whose orientation agrees with Sage's Tate pairing)

        INPUT:

        - ``P`` -- one of the four canonical 3-torsion basis elements.

        OUTPUT:

        A point R with ``((p+1) // 3) * R == P``.

        RAISES:

        - ``ValueError`` if P is not one of the four canonical basis elements.
        """
        P1, P2, Q1, Q2 = self.canonical_basis()
        omega = self._omega

        if   P == P1: target_log = [0, 0, 2, 0]
        elif P == P2: target_log = [0, 0, 0, 2]
        elif P == Q1: target_log = [1, 0, 0, 0]
        elif P == Q2: target_log = [0, 1, 0, 0]
        else:
            raise ValueError(
                "P must be one of the canonical 3-torsion basis elements P1, P2, Q1, Q2"
            )

        F3 = GF(3)

        def _dlog3(v):
            if v == 1:     return F3(0)
            if v == omega: return F3(1)
            return F3(2)

        def _profile_vec(Q):
            return vector(F3, [_dlog3(v) for v in Q.tate_profile(self.canonical_basis(), 3)])

        # Sample random points until their profile matrix has rank 4 over GF(3)
        basis_pts = []
        M_rows = []

        while len(basis_pts) < 4:
            Q = self.random_point()
            v = _profile_vec(Q)
            if Matrix(F3, M_rows + [list(v)]).rank() > len(basis_pts):
                basis_pts.append(Q)
                M_rows.append(list(v))

        M = Matrix(F3, M_rows)

        # Solve coeffs * M = target_log  (Tate profile is additive in log-space)
        coeffs = M.solve_left(vector(F3, target_log))

        R = self.zero()
        for i in range(4):
            if coeffs[i] != 0:
                R = R + ZZ(coeffs[i]) * basis_pts[i]

        return R

    def multiplication_by_m(self, m):
        """
            returns a morphism that performs multiplication by m
        """
        from hessian_morphisms_dim2 import AbelianSurfaceHessianFormHom
        return AbelianSurfaceHessianFormHom(self, m, "scalar_multiplication")


class EvenHessianSurface(HessianCore):
    r"""
    Abelian surface in Hessian form, with the group law whose neutral element is
    an even theta null point.
    """

    _parity = "even"

    def __init__(self, args, omega=None, OO=None, check=True, natural_zero=None):
        """
        Same input as HessianCore, plus optionally the natural zero, i.e. the
        origin handed down by the construction (see natural_zero). This is only
        different from the neutral element after a change of even model.
        """
        HessianCore.__init__(self, args, omega=omega, OO=OO, check=check)
        self._natural_zero = natural_zero

    def _new_surface(self, args, omega=None):
        return EvenHessianSurface(args, omega=omega)

    def _even_model(self):
        return self

    def zero(self):
        """
        Return the neutral element of self.

        NOTE : TODO
        """
        return self._neutral_element

    def short_zero(self):
        """
        Return (t0 : ... t4)
        """

        t0, t1, _, t2, t3, t4, _, _, _ = self._neutral_element
        return (t0, t1, t2, t3, t4)

    def natural_zero(self):
        """
        Return the natural zero. If none was given it is the neutral element;
        this is looked up here and not at construction, since _neutral_element
        is reassigned after construction in some places (e.g. isogeny codomains).
        """
        if self._natural_zero is None:
            return getattr(self, "_neutral_element", None)
        return self._natural_zero

    def _derive_h_from_zero(self):
        # using Prop. 3.8 from Decru & Kunzweiler (even theta null points only)
        t0, t1, t2, t3, t4 = self.short_zero()
        h1 = - (t0**3 + 2*t1**3 - 1*(t2**3 + t3**3 + t4**3)) / (3*(t0*t1**2) - 3*(t2 * t3 * t4))
        h2 = - (t0**3 + 2*t2**3 - 1*(t1**3 + t3**3 + t4**3)) / (3*(t0*t2**2) - 3*(t1 * t3 * t4))
        h3 = - (t0**3 + 2*t3**3 - 1*(t1**3 + t2**3 + t4**3)) / (3*(t0*t3**2) - 3*(t1 * t2 * t4))
        h4 = - (t0**3 + 2*t4**3 - 1*(t1**3 + t2**3 + t3**3)) / (3*(t0*t4**2) - 3*(t1 * t2 * t3))
        return (1, h1, h2, h3, h4)

    def canonical_isogeny(self, R1=None, R2=None, auxP=None):
        """
        Create the canonical (3,3)-isogeny with kernel 3*(R1,R2) = (Q1, Q2).

        This is much faster when R1 and R2 are given, otherwise we need to recover them costly.

        If the codomain is reducible, an auxiliary point auxP
        is required to determine the equations.
        """
        from hessian_morphisms_dim2 import AbelianSurfaceHessianFormHom

        try:
            return self._phi
        except:
            if R1 is None or R2 is None:
                _, _, R1, R2 = self.covering_basis()

            self._phi = AbelianSurfaceHessianFormHom(self, [R1, R2], "isogeny", auxP=auxP)
            return self._phi

    def addition_matrix(self):
        try:
            return self._add_M
        except:
            # Marc's numbering
            t0, t1, t3, t4, t5 = self.short_zero()

            c0 = -t0*t1**3*t3**2 - t0*t3**2*t4**3 + t0**3*t1*t4*t5 + 2*t1*t3**3*t4*t5 - t0*t3**2*t5**3
            c1 = t0*t1*t3*t4**3 - t1**2*t3**2*t4*t5 - t0**2*t4**2*t5**2 + t0*t1*t3*t5**3
            c2 = t0*t1**3*t3*t4 - t1*t3**2*t4**2*t5 - t0**2*t1**2*t5**2 + t0*t3*t4*t5**3
            c3 = -t0**2*t1**2*t4**2 + t0*t1**3*t3*t5 + t0*t3*t4**3*t5 - t1*t3**2*t4*t5**2
            c5 = -t0*t1**2*t3**3 - t0*t1**2*t4**3 + t0**3*t3*t4*t5 + 2*t1**3*t3*t4*t5 - t0*t1**2*t5**3
            c6 = t0*t1*t3**3*t4 - t1**2*t3*t4**2*t5 - t0**2*t3**2*t5**2 + t0*t1*t4*t5**3
            c7 = -t0**2*t3**2*t4**2 + t0*t1*t3**3*t5 + t0*t1*t4**3*t5 - t1**2*t3*t4*t5**2
            c10 = -t0*t1**3*t4**2 - t0*t3**3*t4**2 + t0**3*t1*t3*t5 + 2*t1*t3*t4**3*t5 - t0*t4**2*t5**3
            c11 = -t0**2*t1**2*t3**2 + t0*t1**3*t4*t5 + t0*t3**3*t4*t5 - t1*t3*t4**2*t5**2
            c15 = t0**3*t1*t3*t4 - t0*t1**3*t5**2 - t0*t3**3*t5**2 - t0*t4**3*t5**2 + 2*t1*t3*t4*t5**3

            # addition matrix
            self._add_M = Matrix(self.base_ring(), [[c5,c1,c6,c7],[c1,c0,c2,c3],[c6,c2,c10,c11],[c7,c3,c11,c15]])

            # assert not self._add_M.is_zero()

            return self._add_M

    def _raw_add(self, P, Q):
        """
        The addition law F(P, Q) of bidegree (2,2), evaluated on the affine lifts
        of the points P and Q. Returns a list.
        """
        if self.is_product():
            A0, A1, A2, A3, A4, A5, A6, A7, A8 = P._coords
            B0, B1, B2, B3, B4, B5, B6, B7, B8 = Q._coords
            return [A4*A8*B0**2 - A3*A6*B1*B2 - A1*A2*B3*B6 + A0**2*B4*B8,
                    -A5*A8*B0*B1 + A3*A7*B2**2 + A2**2*B3*B7 - A0*A1*B5*B8,
                    A3*A8*B1**2 - A4*A7*B0*B2 - A0*A2*B4*B7 + A1**2*B3*B8,
                    -A7*A8*B0*B3 + A6**2*B1*B5 + A1*A5*B6**2 - A0*A3*B7*B8,
                    A8**2*B0*B4 - A6*A7*B2*B5 - A2*A5*B6*B7 + A0*A4*B8**2,
                    -A6*A8*B1*B4 + A7**2*B0*B5 + A0*A5*B7**2 - A1*A4*B6*B8,
                    A1*A8*B3**2 - A0*A6*B4*B5 - A4*A5*B0*B6 + A3**2*B1*B8,
                    -A2*A8*B3*B4 + A0*A7*B5**2 + A5**2*B0*B7 - A3*A4*B2*B8,
                    A0*A8*B4**2 - A1*A7*B3*B5 - A3*A5*B1*B7 + A4**2*B0*B8]
        mat = self.addition_matrix()
        if mat.is_zero():
            raise NotImplementedError("no addition law for reducible, non-product surfaces")
        vec1, vec2 = P.vector_form(), Q.vector_form()
        return [vec2[i] * mat * vec1[i] for i in range(9)]

    def _s_coefficient(self):
        """
        Closed form of the linear form s for the addition law given by
        :meth:`addition_matrix` (i.e. for non-product surfaces):

            s(X) = c(t) * X00,

            c(t) = t0^4 Pi + 2 t0 Pi sum_{i=1}^4 t_i^3
                   - t0^2 sum_{1 <= i < j <= 4} t_i^3 t_j^3 - 3 Pi^2,

        where (t0, ..., t4) = short_zero() and Pi = t1 t2 t3 t4. Hence
        s(0~) = t0 * c(t).

        Conjectural: c(t) was obtained by reducing modulo the theta-null relation
        and checked against :meth:`_cubical_s_form` on random Jacobians.
        Returns the scalar c(t).
        """
        try:
            return self._conj_c
        except AttributeError:
            pass
        t0, t1, t2, t3, t4 = self.short_zero()
        Pi = t1*t2*t3*t4
        u = [t1**3, t2**3, t3**3, t4**3]
        sigma1 = sum(u)
        sigma2 = sum(u[i]*u[j] for i in range(4) for j in range(i+1, 4))
        c = t0**4*Pi + 2*t0*Pi*sigma1 - t0**2*sigma2 - 3*Pi**2
        self._conj_c = c
        return c


# the name used everywhere else
AbelianSurfaceHessianForm = EvenHessianSurface


class OddHessianSurface(HessianCore):
    r"""
    Abelian surface in Hessian form, with the group law whose neutral element is
    an odd two-torsion point T of an even model: x (+) y = x + y - T.

    It is the same surface as the even model (same d, h), only the group law
    differs. Everything specific to the odd model is still a TODO(odd).
    """

    _parity = "odd"

    def __init__(self, even, T):
        """
        INPUT:
            - ``even`` -- an EvenHessianSurface
            - ``T`` -- an odd two-torsion point of ``even``, i.e. of the shape
              (0, t1, -t1, t2, t3, t4, -t2, -t4, -t3)
        """
        assert even.is_irreducible()
        assert T._coords[0] == 0, "T is not an odd two-torsion point"
        HessianCore.__init__(self, [even._d, even._h], omega=getattr(even, "_omega", None), OO=list(T._coords))
        self._even = even
        self._natural_zero = even.natural_zero()

    def zero(self):
        """
        Return the neutral element of self, the odd two-torsion point T.
        """
        return self._neutral_element

    def short_zero(self):
        """
        Return (t1 : ... t4), where T = (0, t1, -t1, t2, t3, t4, -t2, -t4, -t3).
        """
        _, t1, _, t2, t3, t4, _, _, _ = self._neutral_element
        return (t1, t2, t3, t4)

    def addition_matrix(self):
        try:
            return self._add_M
        except AttributeError:
            t1, t2, t3, t4 = self.short_zero()
            self._add_M = Matrix(self.base_ring(), [
                [     0, -t1*t2, -t1*t3, -t1*t4],
                [ t1*t2,      0,  t2*t3, -t2*t4],
                [ t1*t3, -t2*t3,      0,  t3*t4],
                [ t1*t4,  t2*t4, -t3*t4,      0]])
            return self._add_M

    def _raw_add(self, P, Q):
        """
        The addition law F(P, Q) on the affine lifts of P and Q, for the group
        law x + y - T. Returns a list.
        """
        mat = self.addition_matrix()
        vec1, vec2 = P.vector_form(), Q.vector_form()
        return [vec2[i] * mat * vec1[i] for i in range(9)]

    def _even_model(self):
        return self._even

    def _new_surface(self, args, omega=None):
        # TODO(odd): build the even codomain and push T through, i.e.
        # EvenHessianSurface(args, omega).to_odd(phi(T))
        raise NotImplementedError("TODO(odd): _new_surface")

    def _s_coefficient(self):
        """
        Return the scalar c with s(X) = c * X00. Note that s(T~) = 0.
        """
        t1, t2, t3, t4 = self.short_zero()
        return -3*t1*t2*t3*t4

    def canonical_isogeny(self, R1=None, R2=None, auxP=None):
        raise NotImplementedError("TODO(odd): canonical_isogeny")

    def _derive_h_from_zero(self):
        raise NotImplementedError("TODO(odd): _derive_h_from_zero")


class AbelianSurfaceHessianPoint(SageObject):
    r"""
    Class for representing points on an Abelian surface in
    Hessian form.


    EXAMPLES::
    """

    def __init__(self, parent, coords, check=True):
        r"""
        Constructs the point P = (x00 : ... : x22) on the abelian surface
        in  Hessian form.
        """
        K = parent._base_ring
        self.__base_ring = K
        self._parent = parent

        assert coords != [0,0,0,0,0,0,0,0,0]

        if check:
            assert all([eq(coords) == 0 for eq in parent._equations])
            self._check = True
        else:
            self._check = False

        self._x00 = K(coords[0])
        self._x01 = K(coords[1])
        self._x02 = K(coords[2])
        self._x10 = K(coords[3])
        self._x11 = K(coords[4])
        self._x12 = K(coords[5])
        self._x20 = K(coords[6])
        self._x21 = K(coords[7])
        self._x22 = K(coords[8])

        self._coords = tuple([K(c) for c in coords])


    def _repr_(self):
        """
        String representation.
        """
        s = "(%s" % self._x00
        s += " : %s" % self._x01
        s += " : %s" % self._x02
        s += " : %s" % self._x10
        s += " : %s" % self._x11
        s += " : %s" % self._x12
        s += " : %s" % self._x20
        s += " : %s" % self._x21
        s += " : %s)" % self._x22
        if not self._check:
            s += "  auxiliary point"
        return s

    def __getitem__(self, n):
        """
        Return the n'th coordinate of this point.
        """
        return self._coords[n]

    def coordinates(self):
        """
        Return coordinates as tuple.
        """
        return self._coords

    def same_point(self, other):
        """
        Check projective equality of the coordinates, whatever the models are.
        """
        P8 = self._parent.ambient_space()
        P = P8(self._coords)
        Q = P8(other._coords)
        return P == Q

    def __eq__(self,other):
        """
        Check projective equality of points on the same model. The same
        coordinates on a model with another neutral element are another point,
        since the group law is different.
        """
        return self._parent == other._parent and self.same_point(other)

    def is_zero(self):
        """
        Check equality with zero
        """
        return self == self._parent.zero()

    def negate(self):
        """
        Return `(-1)*self`.
        """
        x0, x1, x2, x3, x4, x5, x6, x7, x8 = self._coords
        return self._parent([x0, x2, x1, x6, x8, x7, x3, x5, x4])
    
    def __neg__(self):
        return self.negate()

    def _cubing(self):
        """
        On input `self = (x00 : ... : x22)`, output `(x00**3 : ... : x22**3)`.

        COST:
        """
        x0, x1, x2, x3, x4, x5, x6, x7, x8 = self._coords
        return self._parent([x0**3,x1**3,x2**3,x3**3,x4**3,x5**3,x6**3,x7**3,x8**3], check=False)

    def _DFT(self):
        """
        Compute the DFT transform of the point.

        TODO: adapt to twisted case

        COST: 0
        """
        x0, x1, x2, x3, x4, x5, x6, x7, x8 = self._coords
        try:
            omega = self._parent._omega
        except:
            K = self._parent._base_ring
            R = PolynomialRing(K,"x")
            x = R.gen()
            try:
                f = x**2+x+1
                omega = f.roots(multiplicities=False)[0]
                self._parent._set_omega(omega)
                print("The cube root of unity is set to omega = ", omega)
            except:
                raise ValueError("The base field does not contain a cube root of unity.")
        y0 = x0 + x1          + x2          + x3          + x4          + x5          + x6          + x7          + x8
        y1 = x0 + omega*x1    + omega**2*x2 + x3          + omega*x4    + omega**2*x5 + x6          + omega*x7    + omega**2*x8
        y2 = x0 + omega**2*x1 + omega*x2    + x3          + omega**2*x4 + omega*x5    + x6          + omega**2*x7 + omega*x8
        y3 = x0 + x1          + x2          + omega*x3    + omega*x4    + omega*x5    + omega**2*x6 + omega**2*x7 + omega**2*x8
        y4 = x0 + omega*x1    + omega**2*x2 + omega*x3    + omega**2*x4 + x5          + omega**2*x6 + x7          + omega*x8
        y5 = x0 + omega**2*x1 + omega*x2    + omega*x3    + x4          + omega**2*x5 + omega**2*x6 + omega*x7    + x8
        y6 = x0 + x1          + x2          + omega**2*x3 + omega**2*x4 + omega**2*x5 + omega*x6    + omega*x7    + omega*x8
        y7 = x0 + omega*x1    + omega**2*x2 + omega**2*x3 + x4          + omega*x5    + omega*x6    + omega**2*x7 + x8
        y8 = x0 + omega**2*x1 + omega*x2    + omega**2*x3 + omega*x4    + x5          + omega*x6    + x7          + omega**2*x8

        return self._parent([y0,y1,y2,y3,y4,y5,y6,y7,y8], check=False)

    def _scale(self, c):
        """
            Given `self = (x00 : ... : x11)`, and a scaling vector
            (c0, ...,c4) output `(c0 * x00 : ... : c3 * x22)`

            COST: 9 M
        """
        x0, x1, x2, x3, x4, x5, x6, x7, x8 = self._coords
        c0, c1, c2, c3, c4 = c
        y0 = c0*x0
        y1 = c1*x1
        y2 = c1*x2
        y3 = c2*x3
        y4 = c3*x4
        y5 = c4*x5
        y6 = c2*x6
        y7 = c4*x7
        y8 = c3*x8

        return self._parent([y0,y1,y2,y3,y4,y5,y6,y7,y8], check=False)


    def _compute_d(self):
        """
        Compute the domain coefficients d0, ..., d4 given a point on the surface.

        INPUT:
            - arbitrary point P (if the surface is reducible, then P cannot be 3-torsion)

        OUTPUT:
            d0, ..., d4 defining the cubic equations.
        """
        x0, x1, x2, x3, x4, x5, x6, x7, x8 = self._coords

        d0 = x0**3 + x1**3 + x2**3 + x3**3 + x4**3 + x5**3 + x6**3 + x7**3 + x8**3
        d1 = 3*(x0*x1*x2 + x3*x4*x5 + x6*x7*x8)
        d2 = 3*(x0*x3*x6 + x1*x4*x7 + x2*x5*x8)
        d3 = 3*(x0*x4*x8 + x1*x5*x6 + x2*x3*x7)
        d4 = 3*(x0*x5*x7 + x1*x3*x8 + x2*x4*x6)

        assert d0 != 0

        return d0,d1,d2,d3,d4

    def _compute_h(self):
        """
        Compute the domain coefficients h0, ..., h4 given a point on the surface.

        INPUT:
            - arbitrary point P (not 3-torsion)

        OUTPUT:
            h0, ..., h4 defining the quadratic equations.
        """
        x0, x1, x2, x3, x4, x5, x6, x7, x8 = self._coords

        A = Matrix([
            [x0**2, x1*x2, x3*x6, x4*x8, x5*x7],
            [x1**2, x0*x2, x4*x7, x5*x6, x3*x8],
            [x2**2, x0*x1, x5*x8, x3*x7, x4*x6],
            [x3**2, x4*x5, x0*x6, x2*x7, x1*x8],
            [x4**2, x3*x5, x1*x7, x0*x8, x2*x6],
            [x5**2, x3*x4, x2*x8, x1*x6, x0*x7],
            [x6**2, x7*x8, x0*x3, x1*x5, x2*x4],
            [x7**2, x6*x8, x1*x4, x2*x3, x0*x5],
            [x8**2, x6*x7, x2*x5, x0*x4, x1*x3]
        ])

        return tuple(A.right_kernel().gen())


    def evaluate_phi(self):
        """
            Evaluate the (3,3)-isogeny with kernel K_2 at a point.
        """
        try:
            phi = self._phi
        except:
            raise ValueError("The 3-isogeny has not yet been created")
        return phi(self)


    def triple(self):
        """
        Compute `3*self`.

        NOTE: Tripling as computed as a composition of 3-isogenies.

        COST:
        """
        try:
            phi = self._parent._phi
        except:
            # warning: slow
            self._parent._phi = self._parent.canonical_isogeny()
            phi = self._parent._phi
            # raise ValueError("The 3-isogeny has not yet been created")
        try:
            phi_dual = phi._dual
        except:
            phi_dual = phi.dual() #phi dual can also be computed from phi

        P = phi(self)
        P = phi_dual(P)
        #P = P.negate()
        return P

    def _add_P1(self):
        """
        Add P1 to  `self`, where P1 is the 3-torsion point in the
        canonical symplectic basis (P1,P2,Q1,Q2) of A[3].

        Note: this corresponds to the action of the permutation
        (0,1,2)(3,4,5)(6,7,8)
        """
        x0, x1, x2, x3, x4, x5, x6, x7, x8 = self._coords
        parent = self._parent
        return parent([x1,x2,x0,x4,x5,x3,x7,x8,x6])

    def _add_P2(self):
        """
        Add P2 to  `self`, where P2 is the 3-torsion point in the
        canonical symplectic basis (P1,P2,Q1,Q2) of A[3].

        Note: this corresponds to the action of the permutation
        (0,3,6)(1,4,7)(2,5,8)
        """
        x0, x1, x2, x3, x4, x5, x6, x7, x8 = self._coords
        parent = self._parent
        return parent([x3,x4,x5,x6,x7,x8,x0,x1,x2])

    def _add_Q1(self):
        """
        Add Q1 to  `self`, where Q1 is the 3-torsion point in the
        canonical symplectic basis (P1,P2,Q1,Q2) of A[3].

        Note: this corresponds to scaling by third roots of unity
        """
        x0, x1, x2, x3, x4, x5, x6, x7, x8 = self._coords
        parent = self._parent
        omega = parent._omega
        return parent([x0,omega*x1, omega**2*x2, x3, omega*x4, omega**2*x5, x6, omega*x7, omega**2*x8])

    def _add_Q2(self):
        """
        Add Q2 to  `self`, where Q2 is the 3-torsion point in the
        canonical symplectic basis (P1,P2,Q1,Q2) of A[3].

        Note: this corresponds to scaling by third roots of unity
        """
        x0, x1, x2, x3, x4, x5, x6, x7, x8 = self._coords
        parent = self._parent
        omega = parent._omega
        return parent([x0,x1,x2,omega*x3,omega*x4,omega*x5,omega**2*x6,omega**2*x7,omega**2*x8])
    
    def _add_three_torsion(self, a, b, c, d):
        P = self
        
        for i in range(a):
            P = P._add_P1()

        for i in range(b):
            P = P._add_P2()
            
        for i in range(c):
            P = P._add_Q1()
            
        for i in range(d):
            P = P._add_Q2()
            
        return P

    # -----------------------------------------------------------------------
    # Cubical arithmetic and n-pairings
    # -----------------------------------------------------------------------
    #
    # References: Robert, "Fast pairings via biextensions and cubical
    # arithmetic" (ePrint 2024/517); Pope-Reijnders-Robert-Sferlazza-Smith,
    # "Simpler and faster pairings from the Montgomery ladder" (ePrint 2025/672).
    # See literature/context.md.
    #
    # The coordinates x_ij are sections of L = 3*Theta, so the affine lift of a
    # point (its coordinate tuple exactly as stored, NOT normalised) is a
    # cubical point P~ for L. The neutral lift 0~ is ``self._parent.zero()``.
    #
    # Let F be the addition law of bidegree (2,2) (:meth:`_raw_add`). By the
    # theorem of the square there is a linear form s with, exactly on lifts,
    #
    #       F(P~, Q~) = s(P-Q~) * (P+Q~)_cubical,
    #
    # and F(R~, 0~) = s(R~) * R~ determines s. On Jacobians s(X) = c(t) * X00 with
    # c(t) an explicit polynomial in the theta-null (``_s_coefficient``);
    # ``_cubical_s_form`` fits s from random points and is used as a back-up
    # (and on products). Hence
    #
    #       cubical_add:  P+Q~ = F(P~, Q~) / s(P-Q~)
    #       cubical_dbl:  2P~  = F(P~, P~) / s(0~).
    #
    # When s vanishes we conjugate by the theta-group action M_T of a
    # 3-torsion point T (Robert, Lemma 4.12):
    #       P+Q~ = M_T^{-1} F(M_T P~, Q~) / s(M_T (P-Q~)).
    #
    # Pairings (Robert Thm 4.19 / Alg 4.3, 4.4; PRRSS Section 5): for Q in A[n],
    # write ell = n if 3 does not divide n, and ell = n/3 otherwise. A cubical
    # ladder gives ell*Q~ and ell*Q+X~.
    #   * 3 does not divide n:  ell*Q~ = l0 * 0~,  ell*Q+X~ = l1 * X~, and
    #     l1/l0 is the Tate pairing of 3*Theta, i.e. e_n(Q,X)^3; we return its
    #     (3^-1 mod n)-th power.
    #   * 3 | n:  T0 = ell*Q is 3-torsion; translate both outputs by -T0 (theta
    #     group). Then l1/l0 is correct modulo ell-th powers, and the factor
    #     (Z(Q~) Z(X~) / (Z(Q+X~) Z(0~)))^ell, for a linear form Z with divisor
    #     3*(rational divisor), makes it correct modulo n-th powers
    #     (Robert Rem 2.11, Porism 4.25). Z is ZZZ, composed with a 3-torsion
    #     translation if needed so that it does not vanish on the points used.
    # The Weil pairing is the ratio of the two Tate pairings computed with the
    # same lifts P~, Q~, P+Q~; the correction factors then cancel.

    def ZZZ(self):
        """
        Evaluate the theta-null linear form at ``self``.

        The form is::

            d0*x00 + d1*(x01 + x02) + d2*(x10 + x20) + d3*(x11 + x22) + d4*(x12 + x21)

        where ``(d0,...,d4)`` are the surface constants stored in
        ``self._parent._d``. Its divisor is 3 times a rational symmetric theta
        divisor (on a product it is the product of the two flex tangents at
        the neutral point), which is what the Tate pairing normalisation for
        3 | n requires.
        """
        x0, x1, x2, x3, x4, x5, x6, x7, x8 = self._coords
        d0, d1, d2, d3, d4 = self._parent._d
        return d0*x0 + d1*x1 + d1*x2 + d2*x3 + d3*x4 + d4*x5 + d2*x6 + d4*x7 + d3*x8

    def _raw_add(self, other):
        """
        The addition law F(self, other) of bidegree (2,2), evaluated on the
        affine lifts without any shortcut or normalisation. Returns a list.

        The formula depends on the model, so it lives on the parent.
        """
        return self._parent._raw_add(self, other)

    def _translate(self, t):
        """
        Theta-group action M_T on the affine lift, for the 3-torsion point
        T = a*P1 + b*P2 + c*Q1 + d*Q2, where t = (a, b, c, d).
        """
        P = self
        for op, n in zip((AbelianSurfaceHessianPoint._add_P1, AbelianSurfaceHessianPoint._add_P2,
                          AbelianSurfaceHessianPoint._add_Q1, AbelianSurfaceHessianPoint._add_Q2), t):
            for _ in range(n % 3):
                P = op(P)
        return P

    def _untranslate(self, t):
        """
        Inverse of :meth:`_translate`: the action M_T^{-1}, a lift of the
        translation by -T.
        """
        P = self
        ops = (AbelianSurfaceHessianPoint._add_P1, AbelianSurfaceHessianPoint._add_P2,
               AbelianSurfaceHessianPoint._add_Q1, AbelianSurfaceHessianPoint._add_Q2)
        for op, n in reversed(list(zip(ops, t))):
            for _ in range((-n) % 3):
                P = op(P)
        return P

    def _three_torsion_index(self):
        """
        For a 3-torsion point self, return t = (a, b, c, d) such that
        self = a*P1 + b*P2 + c*Q1 + d*Q2 (canonical basis), i.e. such that
        self equals ``zero()._translate(t)`` projectively.
        """
        O = self._parent.zero()
        for t in product(range(3), repeat=4):
            if O._translate(t) == self:
                return t
        raise ValueError("the point is not 3-torsion")

    def scale(self, scalar):
        """
        Return same point, but projectively scaled by scalar
        """
        parent = self._parent
        return parent([scalar*c for c in self._coords])

    def get_ratio(self, other):
        """
        Return lambda such that self~ = lambda * other~ exactly as affine lifts.
        Raises an error if the points are not projectively equal.
        """
        lam = None
        for a, b in zip(self._coords, other._coords):
            if b == 0:
                if a != 0:
                    raise ValueError("points are not projectively equal")
                continue
            if lam is None:
                lam = a / b
            elif a != lam * b:
                raise ValueError("points are not projectively equal")
        return lam

    def cubical_add(self, other, diff):
        """
        Cubical differential addition: return the cubical point self+other~,
        given the cubical points self~, other~ and diff~ = self-other~.
        """
        parent = self._parent
        sv = parent._cubical_s(diff)
        if sv != 0:
            return parent([c / sv for c in self._raw_add(other)], check=False)
        # s(X) = c * X00, and the translations by Q1, Q2 are scalings that fix X00,
        # so only the translations by P1, P2 (permutations) can make s nonzero
        for a, b in product(range(3), repeat=2):
            if (a, b) == (0, 0):
                continue
            t = (a, b, 0, 0)
            sv = parent._cubical_s(diff._translate(t))
            if sv != 0:
                R = parent([c / sv for c in self._translate(t)._raw_add(other)], check=False)
                return R._untranslate(t)
        raise ValueError("s vanishes on all 3-torsion translates of the difference")

    def cubical_dbl(self):
        """
        Cubical doubling: return 2*self~ = cubical_add(self~, self~, 0~).
        """
        return self.cubical_add(self, self._parent.zero())

    def cubical_three_point_ladder(self, X, PX, n):
        """
        Cubical three-point ladder (Robert, Algorithm 4.2).

        INPUT: self = P~, X~, PX~ = P+X~ and an integer n >= 1.
        OUTPUT: the cubical points (n*P~, n*P+X~).

        Invariant: (R0, R1, S) = (k*P~, (k+1)*P~, (k+1)*P+X~); the bits of
        n-1 are processed from the top.
        """
        assert n >= 1
        P = self
        R0, R1, S = self._parent.zero(), P, PX
        for bit in ZZ(n - 1).bits()[::-1] if n > 1 else []:
            if bit == 0:
                R0, R1, S = R0.cubical_dbl(), R1.cubical_add(R0, P), S.cubical_add(R0, PX)
            else:
                R0, R1, S = R1.cubical_add(R0, P), R1.cubical_dbl(), S.cubical_add(R1, X)
        return R1, S

    def cubical_ladder(self, n):
        """
        Cubical scalar multiplication: return the cubical point n*self~.

        INPUT: an integer n.
        OUTPUT: n*P~ for P~ = self, i.e. the affine lift of n*P determined by
        the lifts self~ and 0~ = parent.zero().

        This is a genuine scalar multiplication on affine lifts, not a
        projective one: by homogeneity n*(lam*P~) = lam**(n**2) * (n*P~)
        (Robert, Lemma 4.5), so rescaling the input changes the output.

        Invariant: (R0, R1) = (k*P~, (k+1)*P~), with the difference fixed at
        P~; the bits of n-1 are processed from the top.  Cost per bit:
        1 cDBL + 1 cADD.
        """
        n = ZZ(n)
        if n == 0:
            return self._parent.zero()
        if n < 0:
            # `negate` is already the cubical negation here: it fixes the lift
            # 0~, since zero() has the symmetric shape (z0,z1,z1,z2,z3,z4,z2,z4,z3).
            # (In dimension 1, where 0~ = (0,-1,1), the cubical negation needs the
            # extra sign (-1)^n of 2025 App. A.8; here it does not.)
            return self.negate().cubical_ladder(-n)

        P = self
        R0, R1 = self._parent.zero(), P
        for bit in ZZ(n - 1).bits()[::-1] if n > 1 else []:
            if bit == 0:
                R0, R1 = R0.cubical_dbl(), R1.cubical_add(R0, P)
            else:
                R0, R1 = R1.cubical_add(R0, P), R1.cubical_dbl()
        return R1

    # short aliases
    cADD = cubical_add
    cDBL = cubical_dbl
    cLADDER = cubical_ladder
    c3LADDER = cubical_three_point_ladder

    ## EXCELLENT LIFTS
    def excellent_lift(self):
        """
        assuming self in A[n], rescales self so that [n]A = ~O
        """
        n = self.order()
        if n == 3:
            raise NotImplementedError("see Robert's work to implement")
        
        OO = self._parent.zero()
        nP = self.cLADDER(n)
        assert nP == OO
        
        # assuming we can take these roots
        lamn2 = OO.get_ratio(nP)
        try:
            mu = lamn2.nth_root(n**2)
        except ValueError:
            raise ValueError(
                "no excellent lift over this field: lambda = {} has no {}-th root in {}"
                .format(lamn2, n**2, self._parent.base_ring())
            )
        res = self.scale(mu)

        # verify we have excellent lift
        assert res.cLADDER(n)._coords == OO._coords
        # think this should hold for a canonical lift
        if n > 3 and n % 2 == 1:
            assert res.cLADDER(n + 1)._coords == res._coords

        return res

    def relative_lift(self, P, PT=None):
        """
        Excellent lift relative to P~ and self~, with self = T of order ell and
        self~ assumed excellent.

        Returns the lift P+T~ of P+T characterised by

            P~ + ell*T~ = P~          (exactly, as affine lifts)

        NOTE we normalise `P~ + ell*T~`, computed by the cubical three-point ladder
        from T~, P~ and P+T~.  
        Rescaling P+T~ by mu scales P~ + ell*T~ by mu**ell, so the correction is an
        ell-th root, not the ell**2-th root of `excellent_lift`.

        WARNING: this degenerates if P lies in <T>.
        """
        ell = self.order()
        OO = self._parent.zero()
        assert self.cLADDER(ell)._coords == OO._coords, "self~ is not an excellent lift"

        if PT is None:
            PT = self + P

        # lam = P~ / (P~ + ell*T~)
        lam = P.get_ratio(self.cubical_three_point_ladder(P, PT, ell)[1])
        try:
            mu = lam.nth_root(ell)
        except ValueError:
            raise ValueError(
                "no excellent lift over this field: lambda = {} has no {}-th root in {}"
                .format(lam, ell, self._parent.base_ring())
            )
        res = PT.scale(mu)

        # verify: P~ + ell*T~ = P~
        assert self.cubical_three_point_ladder(P, res, ell)[1]._coords == P._coords
        return res

    def relative_lift_squared(self, P, PT=None):
        """
        Root-free version of `relative_lift` for ell = 2, for formulas that only use
        the SQUARES of the lift (the (2,2) trace formula).

        `relative_lift` rescales P+T by mu with mu**2 = lam, which needs a square root
        of lam in the base field and fails about half of the time.  The square of
        the lift is (mu*PT)**2 = lam * PT**2, which only needs lam.

        OUTPUT: (squares, lam, PT) with PT = P + T (any lift), lam as in relative_lift,
        and squares = [lam * PT_i**2], the coordinates of (mu*PT)**2.  The sign of mu
        does not matter, but `self~` is pinned only up to mu_4 by `excellent_lift`,
        and changing it by nu scales lam by nu**2 = -1.
        """
        ell = self.order()
        assert ell == 2, "only implemented for ell = 2"
        OO = self._parent.zero()
        assert self.cLADDER(ell)._coords == OO._coords, "self~ is not an excellent lift"

        if PT is None:
            PT = self + P

        lam = P.get_ratio(self.cubical_three_point_ladder(P, PT, ell)[1])
        return [lam * c**2 for c in PT._coords], lam, PT


    ### PAIRINGS

    def _cubical_tate(self, Q, QX, n):
        """
        Non-reduced Tate monodromy of Q (n-torsion) against X = self, computed
        with the given lifts Q~, X~ = self~ and QX~ = Q+X~.

        Returns the Tate pairing of 3*Theta, i.e. e_n(Q, X)^3, if 3 does not
        divide n, and e_n(Q, X) itself if 3 | n.
        """
        parent = self._parent
        O = parent.zero()
        X = self
        if n % 3 != 0:
            nQ, nQX = Q.cubical_three_point_ladder(X, QX, n)
            return nQX.get_ratio(X) / nQ.get_ratio(O)

        ell = n // 3
        lQ, lQX = Q.cubical_three_point_ladder(X, QX, ell)
        t = lQ._three_torsion_index()                   # T0 = ell*Q in A[3]
        lam0 = lQ._untranslate(t).get_ratio(O)          # (-T0) . ell*Q~   = lam0 * 0~
        lam1 = lQX._untranslate(t).get_ratio(X)         # (-T0) . ell*Q+X~ = lam1 * X~

        # normalisation with a form Z = ZZZ o M_T of divisor 3*(rational divisor)
        for t in product(range(3), repeat=4):
            Z = [R._translate(t).ZZZ() for R in (Q, X, QX, O)]
            if all(z != 0 for z in Z):
                return lam1 / lam0 * (Z[0] * Z[1] / (Z[2] * Z[3]))**ell
        raise ValueError("no suitable normalising form found")

    def tate_pairing(self, Q, n, QX=None):
        """
        Non-reduced Tate pairing e_n(Q, self) of a rational point Q of order
        dividing n against self, as a representative in Fq^* / (Fq^*)^n.

        Computed with cubical arithmetic on the level-3 coordinates.
        Optionally, the sum ``QX = Q + self`` can be supplied (any lift).
        """
        if QX is None:
            QX = Q + self
        e = self._cubical_tate(Q, QX, n)
        if n % 3 != 0:
            e = e ** ZZ(inverse_mod(3, n))           # e_n^3 -> e_n
        return e

    def reduced_tate_pairing(self, Q, n):
        """
        Reduced Tate pairing e_n(Q, self)^((q-1)/n), an n-th root of unity.
        """
        q = self._parent._base_ring.cardinality()
        assert (q - 1) % n == 0, "mu_n is not contained in the base field"
        return self.tate_pairing(Q, n) ** ((q - 1) // n)

    def tate_profile(self, B, n):
        """
        Return the Tate profile of self with respect to a list B of rational
        points of order dividing n (typically a basis of A[n](Fq)):

            [e_n(T, self) reduced, for T in B].
        """
        return [self.reduced_tate_pairing(T, n) for T in B]

    def weil_pairing(self, Q, n):
        """
        Weil pairing e_n(self, Q) for self, Q in A[n], as the ratio of two
        cubical Tate pairings computed with the same lifts of self, Q and
        self + Q (Robert, Algorithm 4.3).
        """
        P = self
        PQ = P + Q
        e = Q._cubical_tate(P, PQ, n) / P._cubical_tate(Q, PQ, n)
        if n % 3 != 0:
            e = e ** ZZ(inverse_mod(3, n))
        assert e ** n == 1, "Weil pairing is not an n-th root of unity"
        return e

    def normalize(self):
        for xi in self._coords:
            if xi != 0:
                return self._parent([xj / xi for xj in self._coords])
        
        raise ValueError("Invalid point: all zero coordinates")
    
    def random_different_point(self):
        """
            returns a random point on the surface, different from self
        """
        for i in range(10):
            S = self._parent.random_point()
            if self != S:
                return S
            
        raise ValueError("no different points available")

    def vector_form(self):
        A0, A1, A2, A3, A4, A5, A6, A7, A8 = self
        VA0 = vector([A1*A2, A3*A6, A4*A8, A5*A7])
        VA1 = vector([A0*A1, A5*A8, A3*A7, A4*A6])
        VA2 = vector([A0*A2, A4*A7, A5*A6, A3*A8])
        VA3 = vector([A7*A8, A0*A3, A1*A5, A2*A4])
        VA4 = vector([A6*A7, A5*A2, A0*A4, A1*A3])
        VA5 = vector([A6*A8, A4*A1, A2*A3, A0*A5])
        VA6 = vector([A4*A5, A0*A6, A2*A7, A1*A8])
        VA7 = vector([A3*A4, A2*A8, A1*A6, A0*A7])
        VA8 = vector([A3*A5, A1*A7, A0*A8, A2*A6])

        return [VA0,VA1,VA2,VA3,VA4,VA5,VA6,VA7,VA8]
    
    def __add__(self, other):
        assert self._parent == other._parent
        
        if self.is_zero():
            return other
        if other.is_zero():
            return self
        
        if self == other and self == -self:
            return self._parent.zero()
        
        # when the surface is irreducible, we have conjectural addition formulas
        # these also seem to work as long as its just not in product form
        # or there are not too many zeroes in h
        if not self._parent.is_product():
            mat = self._parent.addition_matrix()
            
            if mat.is_zero():
                # detour via product transform
                return self.alternative_add(other)
            
            vec1, vec2 = self.vector_form(), other.vector_form()
            result = []
            for i in range(9):
                result.append(vec2[i] * mat * vec1[i])

            if result == [0, 0, 0, 0, 0, 0, 0, 0, 0]:
                # This is not a bug: F(P,Q) = s(P-Q) * (P+Q) is zero when s(P-Q) = 0,
                # i.e. when the 0-th coordinate of P-Q is zero. On the odd model this
                # happens for every doubling, since s(T) = 0 (T has x0 = 0).
                # As in cubical_add, we translate by a 3-torsion point t instead:
                # F(P+t, Q) = s(P-Q+t) * (P+Q+t), and translate back.
                # (the translations by Q1, Q2 are scalings, which fix x0, so they cannot help)
                for a, b in product(range(3), repeat=2):
                    if (a, b) == (0, 0):
                        continue
                    t = (a, b, 0, 0)
                    result = self._parent._raw_add(self._translate(t), other)
                    if result != [0, 0, 0, 0, 0, 0, 0, 0, 0]:
                        return self._parent(result)._untranslate(t)
                raise ValueError("F vanishes on all 3-torsion translates")

            return self._parent(result)

        if self._parent.is_product():
            # when the surface is reducible
            # TODO: clean up into matrix form
            # TODO: fix bug when self is order 3
            if self != other:
                A0, A1, A2, A3, A4, A5, A6, A7, A8 = self.coordinates()
                B0, B1, B2, B3, B4, B5, B6, B7, B8 = other.coordinates()

                X0 = A4*A8*B0**2 - A3*A6*B1*B2 - A1*A2*B3*B6 + A0**2*B4*B8
                X1 = -A5*A8*B0*B1 + A3*A7*B2**2 + A2**2*B3*B7 - A0*A1*B5*B8
                X2 = A3*A8*B1**2 - A4*A7*B0*B2 - A0*A2*B4*B7 + A1**2*B3*B8
                X3 = -A7*A8*B0*B3 + A6**2*B1*B5 + A1*A5*B6**2 - A0*A3*B7*B8
                X4 = A8**2*B0*B4 - A6*A7*B2*B5 - A2*A5*B6*B7 + A0*A4*B8**2
                X5 = -A6*A8*B1*B4 + A7**2*B0*B5 + A0*A5*B7**2 - A1*A4*B6*B8
                X6 = A1*A8*B3**2 - A0*A6*B4*B5 - A4*A5*B0*B6 + A3**2*B1*B8
                X7 = -A2*A8*B3*B4 + A0*A7*B5**2 + A5**2*B0*B7 - A3*A4*B2*B8
                X8 = A0*A8*B4**2 - A1*A7*B3*B5 - A3*A5*B1*B7 + A4**2*B0*B8

                result = [X0, X1, X2, X3, X4, X5, X6, X7, X8]
                
                if result == [0, 0, 0, 0, 0, 0, 0, 0, 0]:
                    # TODO: strange bug, should explore more
                    # print(f"strange bug with {self} + {other}")
                    
                    # this workaround seems to often work
                    S = self._parent.random_point()
                    return (self + S) + (other + -S)

                return self._parent(result)
            
            S = self.random_different_point()
            return (self + S) + (self - S)
                
        raise NotImplementedError("Unclear situation for surface")

    def alternative_add(self, other):
        """
            when the add matrix is zero (for a reducible, non-product),
            map to the product, perform addition there, map back
        """
        try:
            trafo, invtrafo = self._parent._product_transformation
        except:
            trafo = self._parent.product_structure_transformation()
            invtrafo = trafo.inverse()
            self._parent._product_transformation = (trafo, invtrafo)
        return invtrafo(trafo(self) + trafo(other))

    def __sub__(self, other):
        return self + (-other)

    def __rmul__(self, n):
        """
        Scalar multiplication by an integer n.
        """

        if n == 0:
            return self._parent.zero()
        if n < 0:
            return -self.__rmul__(-n)

        result = self._parent.zero()
        temp = self
        while n > 0:
            if n % 2 == 1:
                result += temp
            temp += temp
            n //= 2
        return result
    
    def order(self):
        """
            A naieve first approach to compute the order of a point,
            derived from the order of the Hessian.
            
            TODO: we can get the order of the Hessian from the associated Jacobian or ell curves.
            Unfortunately, sage hasn't implemented the order of generic Jacobians.
            We therefore assume Hessians of exponent p+1
        """
        p = self._parent.base_ring().characteristic()
        
        if not ((p+1)*self).is_zero():
            raise NotImplementedError("Not implemented yet")

        ## TODO: implement as product tree instead of naive
        ## TODO: bug remains with 3*R when R in A[3] for product A    
        N = p+1
        Q = self
        
        order = 1
        for ell in factor(N):
            R = (N // ell[0]**ell[1] )*Q
            if R.is_zero():
                continue
            
            while not R.is_zero():
                order *= ell[0]
                R = ell[0] * R

        return order

    def coordinate_product(self, other):
        return tuple(self._coords[i]*other._coords[i] for i in range(9))
    
    def _debug(self):
        """
            function to help with debug exploration
        """
        print(f"h = {self._parent._h}")
        print(f"d = {self._parent._d}")
        print(f"OO = {tuple(self._parent.zero())}")
        print(f"H_debug = AbelianSurfaceHessianForm([d,h], omega, OO)")
        print(f"P_debug = {tuple(self)}")
        print(f"P_debug = H_debug(P_debug)")

class HessianEvenKummerSurface(SageObject):
    r"""
    The even model in PP**4 of the Kummer surface of an abelian
    surface in Hessian form.

    EXAMPLES::


    """
    def __init__(self, hessian_surface):
        r"""
        Constructor for the even model Kummer surface from an abelian surface in Hessian form.
        """
        self._hessian_form = hessian_surface
        self._base_ring = hessian_surface.base_ring()
        self._d = hessian_surface._d
        self._h = hessian_surface._h
        self._isogeny_neighbour = None

        # TODO: fix these definitions
        P4 = ProjectiveSpace(4, self._base_ring,"U0,U1,U2,U3,U4")
        # P4.inject_variables()        
        U0, U1, U2, U3, U4 = P4.gens()
        
        self._ambient_space = P4
        h0,h1,h2,h3,h4 = self._h
        self._quadric = 2*U0*(2*h0**2*U0 + h1**2*U1 + h2**2*U2 + h3**2*U3 + h4**2*U4) + 2*h0*(h1*U1**2 + h2*U2**2 + h3*U3**2 + h4*U4**2) +  2*((h3*h4)*U1*U2 + (h2*h4)*U1*U3 + (h1*h4)*U2*U3 + (h2*h3)*U1*U4 + (h1*h3)*U2*U4 + (h1*h2)*U3*U4)
        self._cubic = None #TODO: compute the equation for the cubic equation


    def __repr__(self):
        r"""
        String representation of the Kummer surface.
        """
        return f"Even model of the Kummer surface of {self._hessian_form}"

    def __call__(self, coords, check=True):
        r"""
        Create a Kummer point from the coordinates.
        """
        return HessianEvenKummerSurfacePoint(self, coords, check=check)


class HessianEvenKummerSurfacePoint(SageObject):
    r"""
    Class for representing points on the even model of
    a Kummer surface in Hessian form.

    EXAMPLES:


    """

    def __init__(self, parent, coords, check=True):
        r"""
        On input (x00 : ... :x22), construct the point
        P = (x00 : x01 + x02 : x10 + x20 : x11 + x22 : x12 + x21)
        on the Kummer surface.

        Alternatively, the input can directly be a tuple
        (u0 : ... : u4) representing a point on the Kummer surface.
        """
        if isinstance(coords, AbelianSurfaceHessianPoint):
            coords = coords._coords
        K = parent._base_ring
        self.__base_ring = K

        self._parent = parent

        if len(coords) == 9:
            x00, x01, x02, x10, x11, x12, x20, x21, x22 = coords
            u0 = x00
            u1 = x01 + x02
            u2 = x10 + x20
            u3 = x11 + x22
            u4 = x12 + x21

        if len(coords) == 5:
            u0, u1, u2, u3, u4 = coords

        if check:
            assert parent._quadric(u0,u1,u2,u3,u4) == 0
            assert True #TODO: check that the cubic equation vanishes
        self._coords = (u0,u1,u2,u3,u4)


    def _repr_(self):
        """
        String representation.
        """
        s = "(%s" % self._coords[0]
        s += " : %s" % self._coords[1]
        s += " : %s" % self._coords[2]
        s += " : %s" % self._coords[3]
        s += " : %s)" % self._coords[4]
        return s

    def coordinates(self):
        return self._coords

    def __eq__(self,other):
        P4 = self._parent._ambient_space
        P = P4(self._coords)
        Q = P4(other._coords)
        return P == Q

    def _cubing(self):
        """
        On input (u0 : ... : u4),
        compute (x00**3 :  ... : x12**3 + x21**3).

        TODO

        COST:
        """
        pass

    def _DFT(self):
        """
        Given x, u, output x + u, 2*x - u

        COST: 0
        """
        u0,u1,u2,u3,u4 = self._coords

        y0 = u0 + 2*u1 + 2*u2 + 2*u3 + 2*u4
        y1 = u0 - u1 + 2*u2 - u3 - u4
        y2 = u0 + 2*u1 - u2 - u3 - u4
        y3 = u0 - u1 - u2 - u3 + 2*u4
        y4 = u0 - u1 - u2 + 2*u3 - u4

        #Note: technically, the point is no longer on the same Kummer surface
        self._parent([y0,y1,y2,y3,y4], check=False)

    def _scale(self, c):
        """
            Given `self = (u0 : ... : u4)` and `c = (c0 : ... : c4)`,
            output `(c0 * u0 : ... : c4 * u4)`

            COST: 5 M
        """
        u0,u1,u2,u3,u4 = self._coords
        c0,c1,c2,c3,c4 = c

        uc0 = u0*c0
        uc1 = u1*c1
        uc2 = u2*c2
        uc3 = u3*c3
        uc4 = u4*c4

        #Note: technically, the point is no longer on the same Kummer surface
        return self._parent([uc0,uc1,uc2,uc3,uc4], check=False)

    def evaluate_phi_1(self):
        """
            COST:
        """
        pass


    def xTRPL(self):
        """
            Triple the point.

            NOTE: Tripling is computed as a composition of 3-isogenies.

            COST:
        """
        pass


class HessianOddKummerSurface(SageObject):
    r"""
    The odd model in PP**3 of the Kummer surface of an abelian
    surface in Hessian form.

    EXAMPLES::



    """
    def __init__(self, hessian_surface):
        r"""
        Constructor for the even model Kummer surface from an abelian surface in Hessian form.
        """
        self._hessian_form = hessian_surface
        self._base_ring = hessian_surface.base_ring()
        self._d = hessian_surface._d
        self._h = hessian_surface._h
        self._isogeny_neighbour = None

        P3 = ProjectiveSpace(3, self._base_ring, 'V1,V2,V3,V4')
        # P3.inject_variables()
        V1,V2,V3,V4 = P3.gens()
        
        self._ambient_space = P3
        h0,h1,h2,h3,h4 = self._h

        c0 = 4*h0**3 + h1**3 + h2**3 + h3**3 + h4**3
        c1 = h0*h1**2 + h2*h3*h4
        c2 = h0*h2**2 + h1*h3*h4
        c3 = h0*h3**2 + h1*h2*h4
        c4 = h0*h4**2 + h1*h2*h3
        self._defining_equation = c0 * V1*V2*V3*V4 - c1 * V1 * (V2**3 + V3**3 + V4**3) + c2 * V2 * (V1**3 + V3**3 - V4**3) + c3 * V3 * (V1**3 - V2**3 + V4**3) + c4 * V4 * (V1**3 + V2**3 - V3**3)


    def __repr__(self):
        r"""
        String representation of the Kummer surface.
        """
        return f"Odd model of the Kummer surface of {self._hessian_form}"

    def __call__(self, coords):
        r"""
        Create a Kummer point from the coordinates.
        """
        return HessianOddKummerSurfacePoint(self, coords)

    def random_point(self):
        r"""
        Samples a random point on the Kummer surface.
        """
        roots = []
        while not roots:
            fixed_coords = [self._base_ring.random_element() for _ in range(3)]
            R = PolynomialRing(self._base_ring, "x")
            x = R.gen()
            equation = self._defining_equation(fixed_coords + [x])
            roots = [r for r, _ in equation.roots()]
        last_coord = sample(roots, 1)[0]
        return self(fixed_coords + [last_coord])


class HessianOddKummerSurfacePoint(SageObject):
    r"""
    Class for representing points on the odd model of
    a Kummer surface in Hessian form.

    EXAMPLES:


    """

    def __init__(self, parent, coords, check=True):
        r"""
        On input (x00 : ... : x22), construct the point
        P = (x01 - x02 : x10 - x20 : x11 - x22 : x12 - x21)
        on the Kummer surface.

        Alternatively, the input can directly be a tuple
        (v1 : ... : v4) representing a point on the Kummer surface.
        """
        if isinstance(coords, AbelianSurfaceHessianPoint):
            coords = coords._coords
        K = parent._base_ring
        self.__base_ring = K

        self._parent = parent

        if len(coords) == 9:
            x00, x01, x02, x10, x11, x12, x20, x21, x22 = coords
            v1 = x01 - x02
            v2 = x10 - x20
            v3 = x11 - x22
            v4 = x12 - x21

        if len(coords) == 4:
            v1, v2, v3, v4 = coords

        if check:
            assert parent._defining_equation(v1,v2,v3,v4) == 0
            assert True #TODO: check that the cubic equation vanishes
        self._coords = (v1,v2,v3,v4)


    def __repr__(self):
        """
        String representation.
        """
        s = "(%s" % self._coords[0]
        s += " : %s" % self._coords[1]
        s += " : %s" % self._coords[2]
        s += " : %s" % self._coords[3]
        return s

    def coordinates(self):
        return self._coords

    def __eq__(self,other):
        P3 = self._parent._ambient_space
        P = P3(self._coords)
        Q = P3(other._coords)
        return P == Q

    def lift(self, all_solutions=False):
        """
            Lift the point to a point on the abelian surface.
            If `all_solutions=True`, provide both lifts.

            EXAMPLES::
        """
        K = self._parent._base_ring
        A = self._parent._hessian_form
        try:
            u0 = K.one()
            S = PolynomialRing(K, "x0,x1,x2,x3,x4,x5,x6,x7,x8")
            x0,x1,x2,x3,x4,x5,x6,x7,x8 = S.gens()
            h0,h1,h2,h3,h4 = self._parent._h
            v1,v2,v3,v4 = self._coords
            relations = [x1-x2 - v1, x3-x6 - v2, x4-x8 - v3, x5-x7 - v4] #definition of the vi
            equations = self._parent._hessian_form._equations
            I = S.ideal(equations+relations)
            V = I.variety() # note that the above contains many linear relations, and only one square-root computation is necessary.
            if not V:
                return None
            elif all_solutions:
                solutions = []
                for v in V:
                    #x0,x1,x2,x3,x4,x5,x6,x7,x8 = 2*u0, v[u1] + v1, v[u1] - v1, v[u2] + v2, v[u3] + v3, v[u4] + v4, v[u2] - v2, v[u4] - v4, v[u3] - v4
                    x00,x01,x02,x10,x11,x12,x20,x21,x22 = v[x0],v[x1],v[x2],v[x3],v[x4],v[x5],v[x6],v[x7],v[x8]
                    solutions.append(A([x00,x01,x02,x10,x11,x12,x20,x21,x22]))
                return solutions
            else:
                v = V[0]
                x00,x01,x02,x10,x11,x12,x20,x21,x22 = v[x0],v[x1],v[x2],v[x3],v[x4],v[x5],v[x6],v[x7],v[x8]
                #x0,x1,x2,x3,x4,x5,x6,x7,x8 = 2*u0, v[u1] + v1, v[u1] - v1, v[u2] + v2, v[u3] + v3, v[u4] + v4, v[u2] - v2, v[u4] - v4, v[u3] - v4
                solution = A([x00,x01,x02,x10,x11,x12,x20,x21,x22])
                return solution
        except:
            raise NotImplementedError("seems to be an exceptional case")


    def _cubing(self):
        """
        On input (v1 : ... : v4),
        compute (x01**3 - x02**3 :  ... : x12**3 - x21**3).

        TODO

        COST:
        """
        pass

    def _DFT(self):
        """
        Given x, u, output x + u, 2*x - u

        COST: 0
        """
        v1,v2,v3,v4 = self._coords

        y1 =  v1 + v3 - v4
        y2 =  v2 + v3 + v4
        y3 =  v1 + v2 - v3
        y4 = -v1 + v2 - v4

        #Note: technically, the point is no longer on the same Kummer surface
        self._parent([y1,y2,y3,y4], check=False)

    def _scale(self, c):
        """
            Given `self = (u0 : ... : u4)` and `c = (c0 : ... : c4)`,
            output `(c0 * u0 : ... : c4 * u4)`

            COST: 5 M
        """
        u1,u2,u3,u4 = self._coords
        if len(c) == 4:
            c1,c2,c3,c4 = c
        elif len(c) == 5:
            _,c1,c2,c3,c4 = c

        vc1 = v1*c1
        vc2 = v2*c2
        vc3 = v3*c3
        vc4 = v4*c4

        #Note: technically, the point is no longer on the same Kummer surface
        return self._parent([vc1,vc2,vc3,vc4], check=False)

    def evaluate_phi(self):
        """
            COST:
        """
        pass


    def TRPL(self):
        """
            Triple the point.

            NOTE: Tripling is computed as a composition of 3-isogenies.

            COST:
        """
        pass