import json
from isogeny_chain_dim2 import *

path = "WIP/infinity_p53_k3_seed0.json"      # the file written above
with open(path) as f:
    data = json.load(f)

p, k, seed = data["p"], data["k"], data["seed"]
F1 = GF(p)
R.<x> = F1[]
Fp.<om> = GF(p^2, modulus=x^2+x+1)
omega = om

unelt = lambda c: Fp(c)                      # [a, b]  ->  a + b*om
d = tuple(unelt(c) for c in data["d"])
h = tuple(unelt(c) for c in data["h"])
zero = [unelt(c) for c in data["zero"]]
H = AbelianSurfaceHessianForm([d, h], omega=omega, OO=zero)
D = [H([unelt(c) for c in P], check=False) for P in data["infinity"]]
evens = [H([unelt(c) for c in P]) for P in data["even_two_torsion"]]
odds = [H([unelt(c) for c in P]) for P in data["odd_two_torsion"]]
print(H)
print(len(D), "points on X00 = 0 loaded")