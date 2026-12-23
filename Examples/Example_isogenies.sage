"""
    gonna try to do a (7,7) isogeny here, but generally every
    ell should work
"""
from isogeny_chain_dim2 import *
from random import randint

k = 3
p = 7*3^k*8 - 1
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


# ---------------------------------------------------------------- the kernel

# we pick random points of order 7, although we make it diagonal to make
# it easier to compute
ell = 7

P7, Q7 = E1.torsion_basis(ell)
P7p, Q7p = E2.torsion_basis(ell)

K1 = P7 + randint(0,ell)*Q7
K2 = P7p + randint(0,ell)*Q7p

φ1 = E1.isogeny(K1); E3 = φ1.codomain()
φ2 = E2.isogeny(K2); E4 = φ2.codomain()

# so E1 x E2 → E3 x E4 is a (7,7)-isogeny, push chain through
(Rp,Sp),(Rp_9,Sp_9) = translate_to_Hessian((φ1(P1),φ2(P2),φ1(Q1),φ2(Q2)),k,(a,b,c),E3,E4)
Ap = Rp._parent
H4,H3 = Ap._elliptic_curves
Phip = compute_isogeny_chain((Rp,Sp), (Rp_9,Sp_9), k-1, (a,b,c))
Hp = Phip.codomain()


## now as a (7,7)-isogeny on the hessian
ker = [ Phi(A([H2(E2(0)), H1(K1)])), Phi(A([H2(K2), H1(E1(0))])) ]
Φ = H.isogeny(ker)
print(f"Codomain computation of (7,7)-isogeny works: {Φ.codomain() == Hp}")

## lets try evaluation of a random point, probably best to take 2-torsion
## so its coprime to the isogenies
for i in range(10):
    while True:
        P = ((p+1) // 2)*E1.random_element()
        Q = ((p+1) // 2)*E2.random_element()
        if P.order()*Q.order() != 1:
            break

    R = Phi(A([H2(Q), H1(P)]))
    target = Phip(Ap([H4(φ2(Q)), H3(φ1(P))]))

    print(f"Evaluation of random point works: {Φ(R) == target}")