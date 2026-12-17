"""
Shared setup for the tests: the field, and a random (3^k,3^k)-chain out of a
product of elliptic curves, ending in a random Jacobian H.

Every test starts with start("name"), which seeds Sage's random number
generator, so a failure means the code changed, not the dice.  To try other
random surfaces: SEED=7 tests/run_all.sh
"""
import os
from types import SimpleNamespace

from isogeny_chain_dim2 import *

k = 4
p = 8*3^k - 1
F1 = GF(p)
R.<x> = F1[]
Fp.<om> = GF(p^2, modulus=x^2+x+1)
omega = om


def start(name):
    seed = int(os.environ.get("SEED", 0))
    set_random_seed(seed)
    print("{} (seed {})".format(name, seed))


def make_chain():
    """
    E1 x E2 with E2 isogenous to E1, a random (3^k,3^k)-chain Phi out of it, and
    its codomain H (an irreducible Hessian surface).  The chain setup fails now
    and then for an unlucky random kernel (all-zero scalars), so just try again.
    """
    while True:
        try:
            E1 = EllipticCurve(Fp, [1,0])
            E2 = E1.isogeny(3^5*E1.random_element()).codomain()
            P1,P2,Q1,Q2 = create_basis(E1,E2,k,omega=omega)
            a = ZZ.random_element(3^(k-1))
            b = 1 + 3*ZZ.random_element(3^(k-2))    # b != 0: first step non-diagonal
            c = ZZ.random_element(3^(k-1))
            (R,S),(R_9,S_9) = translate_to_Hessian((P1,P2,Q1,Q2),k,(a,b,c),E1,E2)
            A = R._parent
            Phi = compute_isogeny_chain((R,S), (R_9,S_9), k-1, (a,b,c))
            H = Phi.codomain()
            if not H.is_irreducible():
                continue
        except (ValueError, ZeroDivisionError, ArithmeticError, AssertionError):
            continue
        H2,H1 = A._elliptic_curves
        return SimpleNamespace(E1=E1, E2=E2, P1=P1, P2=P2, Q1=Q1, Q2=Q2,
                               abc=(a,b,c), A=A, H1=H1, H2=H2, Phi=Phi, H=H)


def push(C, r1, r2):
    """ the image in H of the point (r1, r2) of E1 x E2 """
    return C.Phi(C.A([C.H2(r2), C.H1(r1)]))
