"""
    gonna try to do a (7,7) isogeny here, but generally every
    ell should work
"""
from isogeny_chain_dim2 import *
from random import randint

k = 3
p = 4*3^k*5*7 - 1
F1 = GF(p)
R.<x> = F1[]
Fp.<om> = GF(p^2, modulus=x^2+x+1)
omega = om

# 7-torsion is rational over Fp^2
# we set up a parallel chain and verify they become equal

# ---------------------------------------------------------------- the chain

# Occasionally the chain setup fails: just pick another chain then.
while True:
    try:
        E1 = EllipticCurve(Fp, [1,0])
        # "random" isogenous curve with the same product structure
        P = E1.random_element()
        E2 = E1.isogeny(P, algorithm='factored').codomain()

        P1,P2,Q1,Q2 = create_basis(E1,E2,k,omega=omega)

        a = ZZ.random_element(3^(k-1))
        b = ZZ.random_element(3^(k-2))
        c = ZZ.random_element(3^(k-1))
        b = 1 + 3*b # need b!=0, so that the first isogeny is non-diagonal.

        (R,S),(R_9,S_9) = translate_to_Hessian((P1,P2,Q1,Q2),k,(a,b,c),E1,E2)
        A = R._parent
        Phi = compute_isogeny_chain((R,S), (R_9,S_9), k-1, (a,b,c))

        H = Phi.codomain()
        H2,H1 = A._elliptic_curves

    except (ValueError, ZeroDivisionError, ArithmeticError, AssertionError, NotImplementedError):
        # the chain setup also fails for an unlucky random kernel
        continue

    break


while True:
    P = 27*H.random_point()
    if P.order() == 4*5*7:
        break

## at once is too slow for isotropic kernel, need to do per factor
P4 = 5*7*P
P5 = 4*7*P
P7 = 4*5*P

while True:
    Q4 = 27*5*7*H.random_point()
    if Q4 in [i*P4 for i in range(4)]:
        continue
    if Q4.order() == P4.order() and P4.weil_pairing(Q4, 4) == 1:
        break

while True:
    Q5 = 27*4*7*H.random_point()
    if Q5 in [i*P5 for i in range(5)]:
        continue
    if Q5.order() == P5.order() and P5.weil_pairing(Q5, 5) == 1:
        break

while True:
    Q7 = 27*4*5*H.random_point()
    if Q7 in [i*P7 for i in range(7)]:
        continue
    if Q7.order() == P7.order() and P7.weil_pairing(Q7, 7) == 1:
        break

Q = Q4 + Q5 + Q7
assert P.order() == Q.order()
assert P.weil_pairing(Q, P.order()) == 1

ker = [P,Q]
print(H.isogeny(ker))