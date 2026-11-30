#!/usr/bin/env python3
"""Split-prime receipt for every physical interior dormant order."""
from itertools import permutations
from math import prod

p = 239
roots = [61,99,120,141,179]
D = [-1,20,-120,300,-330,132]
assert 132 % p and len(set(roots))==5 and not set(roots)&{0,1}
assert all(sum(a*x**k for k,a in enumerate(D))%p==0 for x in roots)

def det(a):
    n = len(a)
    return sum((-1)**sum(P[i]>P[j] for i in range(n) for j in range(i+1,n)) *
               prod(a[i][P[i]] for i in range(n))
               for P in permutations(range(n))) % p

J = {x:[pow(x,k+1,p)*pow(k+1,-1,p)%p for k in range(5)] for x in roots}
R = {x:[(1-pow(x,k+1,p))*pow(k+1,-1,p)%p for k in range(5)] for x in roots}
e0,e1 = [1,0,0,0,0],[1]*5

def restrict(a,f):
    return [sum(x*a[i+j] for i,x in enumerate(f)) % p for j in range(3)]

dl,dr,obstruction = [],[],[]
for x,t,q,z in permutations(roots,4):
    f,g = [0,-x,1],[-z,1+z,-1]
    den_b = det([restrict(J[x],f),restrict(e1,f),restrict(J[t],f)])
    den_a = det([restrict(e0,g),restrict(R[z],g),restrict(R[q],g)])
    dl.append(den_b); dr.append(den_a)
    beta = det([restrict(J[x],f),restrict(R[z],f),restrict(J[t],f)]) * pow(den_b,-1,p) % p
    alpha = det([restrict(J[x],g),restrict(R[z],g),restrict(R[q],g)]) * pow(den_a,-1,p) % p
    r = [v-alpha*w for v,w in zip(J[x],e0)]
    s = [v-beta*w for v,w in zip(R[z],e1)]
    obstruction.append(det([r[1:],s[1:],r[:4],s[:4]]))
assert (len(obstruction),prod(dl)%p,prod(dr)%p,prod(obstruction)%p)==(120,145,145,109)
print("PASS: 120 fixed-grid three-row denominators and Hankel shift obstructions mod239")
