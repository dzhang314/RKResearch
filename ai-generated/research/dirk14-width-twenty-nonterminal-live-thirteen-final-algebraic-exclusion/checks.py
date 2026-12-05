#!/usr/bin/env python3
"""Exact endpoint cofactors, homogeneous jet upper bound, finite remnant norms.

All polynomials here use ordinary integer/Fraction arithmetic. The large
matrix is generated from primitive integer minors, never numerical roots.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import reduce
from itertools import combinations, permutations, product
from math import comb, gcd, isqrt, lcm
from pathlib import Path
import subprocess
import sys

mode, data, rank_binary = sys.argv[1:]
assert mode in ('standard', 'direct')
direct = mode == 'direct'

def clean(f):
    return {e:c for e,c in f.items() if c}

def add(*fs):
    z = defaultdict(int)
    for f in fs:
        for e,c in f.items():
            z[e] += c
    return clean(z)

def scale(f,c):
    return clean({e:c*v for e,v in f.items()})

def mul(f,g):
    z = defaultdict(int)
    for (i,j),c in f.items():
        for (k,l),d in g.items():
            z[i+k,j+l] += c*d
    return clean(z)

def mon(i,j,c=1):
    return {(i,j):c}

def det(R):
    n=len(R)
    assert all(len(r)==n for r in R)
    if n==1:
        return R[0][0]
    if direct:  # recursive Laplace expansion, independent of permutation summation
        return add(*(scale(mul(R[0][j],det([r[:j]+r[j+1:] for r in R[1:]])),
                           (-1)**j) for j in range(n)))
    z={}
    for perm in permutations(range(n)):
        sign=(-1)**sum(perm[i]>perm[j] for i in range(n) for j in range(i+1,n))
        v=reduce(mul,(R[i][j] for i,j in enumerate(perm)),mon(0,0))
        z=add(z,scale(v,sign))
    return z

R=[]
for k in (0,1):
    R.append([mon(j,0,60//(j+k+1)) for j in range(5)])
for k in (0,1):
    R.append([clean({(0,i):(60//(i+k+1))*comb(j,i)*(-1)**i
                     for i in range(j+1)}) for j in range(5)])
assert all(60%(j+k+1)==0 for j in range(5) for k in (0,1))
p=[]
for j in range(5):
    q=scale(det([r[:j]+r[j+1:] for r in R]),(-1)**j)
    assert q and all(i>=1 and k>=1 and c%300==0 for (i,k),c in q.items())
    p.append({(i-1,k-1):c//300 for (i,k),c in q.items()})
assert max(i+j for f in p for i,j in f)==8
assert all(not add(*(mul(r[j],p[j]) for j in range(5))) for r in R)
print('Integer signed endpoint cofactors: 5, divide exactly by 300*a*s, degree <= 8',flush=True)

a,s=mon(1,0),mon(0,1)
one=mon(0,0)
d=add(one,scale(s,-1))
D=lcm(*range(1,15))
assert D==360360
m=[]
for k in range(8):
    m.append(add(*(mul(p[j],add(mon(0,0,D//(j+k+3)),
                               scale(add(a,d),-D//(j+k+2)),
                               scale(mul(a,d),D//(j+k+1))))
                   for j in range(5))))
assert max(i+j for f in m for i,j in f)==10
M=[[m[i+j] for j in range(3)] for i in range(6)]
F=[]
for I in combinations(range(6),3):
    z=det([M[i] for i in I])
    assert z and max(i+j for i,j in z)==30
    content=reduce(gcd,map(abs,z.values()))
    F.append({e:c//content for e,c in z.items()})
assert len(F)==20
print('Hankel minors: 20 nonzero primitive integer polynomials of degree 30',flush=True)

# Polynomial division for exact local conditions and Sturm.
def trim(f):
    f=list(f)
    while f and not f[-1]: f.pop()
    return f

def rem(f,g):
    r=trim(map(Q,f))
    g=trim(map(Q,g))
    assert g
    while len(r)>=len(g):
        k=len(r)-len(g)
        q=r[-1]/g[-1]
        for i,v in enumerate(g):
            r[i+k]-=q*v
        r=trim(r)
    return r

for sign,g in [(-1,[-5,0,1]),(1,[5,-10,4])]:
    for f in p:
        z=[0]*9
        for (i,j),c in f.items():
            z[i+j]+=c*sign**j
        assert not rem(z,g)
print('Four distinct finite quadratic points: all cofactors vanish exactly',flush=True)

# Local Taylor expansions in chosen projective charts.
def coord(f,degree,chart):
    z=defaultdict(int)
    for (i,j),c in f.items():
        h=degree-i-j
        assert h>=0
        if chart=='11':
            for u in range(i+1):
                for v in range(j+1):
                    z[u,v]+=c*comb(i,u)*comb(j,v)
        elif chart=='A':
            z[i,h]+=c             # [a:s:z]=[x:1:y]
        elif chart=='S':
            z[j,h]+=c             # [a:s:z]=[1:x:y]
        elif chart=='AS':
            for u in range(j+1):
                for v in range(j-u+1):
                    z[u,h+v]+=c*comb(j,u)*comb(j-u,v)*(-1)**(j-u-v)
                                    # [a:s:z]=[1:-1+x+y:y]
        else:
            raise ValueError(chart)
    return clean(z)

def inside(f,gens):
    return all(any(i>=u and j>=v for u,v in gens) for i,j in f)

J0=[(1,1),(4,0),(0,4)]
Jinf=[(1,2),(4,0),(0,6)]
assert all(inside(coord(f,8,'11'),J0) for f in p)
assert all(inside(coord(f,8,'AS'),Jinf) for f in p)
for ch in ['A','S']:
    assert all(all(i+j>=2 for i,j in coord(f,8,ch)) for f in p)
    assert all(all(i+j>=3 for i,j in coord(f,10,ch)) for f in m)
print('At (1,1): p in (xy,x^4,y^4); opposite infinity: p in (xy^2,x^4,y^6)',flush=True)
print('Other two infinity points: homogeneous moments vanish to order >= 3',flush=True)

def ideal_cube(gens,r):
    cube={tuple(map(sum,zip(*g))) for g in product(gens,repeat=3)}
    assert all(inside(mon(i,r-i),cube) for i in range(r+1))
    return sum(not inside(mon(i,j),cube) for i in range(r) for j in range(r-i))

c0=ideal_cube(J0,12)
ci=ideal_cube(Jinf,18)
assert (c0,ci)==(45,78)
lengths=[6]*4+[c0,45,45,ci]
protect=[3]*4+[12,9,9,18]
assert sum(lengths)==237 and sum(protect)==60
print('Eight projective jet conditions: lengths (6,6,6,6,45,45,45,78), total 237; protective degrees sum 60',flush=True)

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
assert prime(101)
with Path(data).open('w') as out:
    print(len(F),file=out)
    for f in F:
        terms=sorted((i,j,c%101) for (i,j),c in f.items() if c%101)
        assert terms
        print(len(terms),file=out)
        for t in terms: print(*t,file=out)
subprocess.run([rank_binary,str(data),mode],check=True)

# Exact Sturm test: there are no real solutions of |P_7(t)|=1
# other than t=-1,+1.
def umul(f,g):
    z=[0]*(len(f)+len(g)-1)
    for i,c in enumerate(f):
        for j,d in enumerate(g):
            z[i+j]+=c*d
    return trim(z)

L7=[0,-35,0,315,0,-693,0,429]  # 16 times the standard Legendre P_7
square=umul(L7,L7)
square[0]-=256
quot=[0]*(len(square)-2)
work=square[:]
for i in range(len(work)-1,1,-1):
    quot[i-2]=work[i]
    work[i-2]+=work[i]
    work[i]=0
assert not any(work) and len(quot)==13 and quot[-1]
sturm=[list(map(Q,quot)),[Q(i*quot[i]) for i in range(1,len(quot))]]
while True:
    r=rem(sturm[-2],sturm[-1])
    if not r: break
    sturm.append([-v for v in r])
assert len(sturm[-1])==1
def variations(side):
    signs=[(1 if f[-1]>0 else -1)*side**(len(f)-1) for f in sturm]
    return sum(x!=y for x,y in zip(signs,signs[1:]))
vm,vp=variations(-1),variations(1)
assert vm==vp
print(f'Sturm quotient of 256*(P_7(t)^2-1) by (t^2-1): variations {vm},{vp}; no real roots',flush=True)

L={n:[(-1)**(n-i)*comb(n,i)*comb(n+i,i) for i in range(n+1)] for n in (6,7)}
def ev(f,x,p):
    if direct:
        y=0
        for c in reversed(f): y=(y*x+c)%p
        return y
    return sum(c*pow(x,i,p) for i,c in enumerate(f))%p

def cut(f,a,p):
    g=[0]*(len(f)-1)
    g[-1]=f[-1]
    for j in range(len(g)-1,0,-1): g[j-1]=(f[j]+a*g[j])%p
    assert (f[0]+a*g[0])%p==0
    assert [v%p for v in umul(g,[-a,1])]==f
    return g

for typ,pmod,expected in [(0,21839,{2627:14918,19212:1912}),
                            (1,5519,{3872:4139,4409:895})]:
    assert prime(pmod) and pmod>14
    roots=[x for x in range(pmod) if
           (x*x-5 if typ==0 else 4*x*x-10*x+5)%pmod==0]
    assert roots==sorted(expected)
    for aa in roots:
        ss=(-aa if typ==0 else aa)%pmod
        dd=(1-ss)%pmod
        assert aa and ss and aa!=dd
        l7a,l7d=ev(L[7],aa,pmod),ev(L[7],dd,pmod)
        assert l7a and l7d
        ra=ev(L[6],aa,pmod)*pow(l7a,-1,pmod)%pmod
        rd=ev(L[6],dd,pmod)*pow(l7d,-1,pmod)%pmod
        B=(rd-ra)*pow(dd-aa,-1,pmod)%pmod
        A=(ra-B*aa)%pmod
        pol=[((L[6][j] if j<7 else 0)-A*(L[7][j] if j<8 else 0)
              -B*(L[7][j-1] if j>0 else 0))%pmod for j in range(9)]
        assert B and pol[-1]
        pol=[v*pow(pol[-1],-1,pmod)%pmod for v in pol]
        sextic=cut(cut(pol,aa,pmod),dd,pmod)
        rr=[x for x in range(pmod) if ev(sextic,x,pmod)==0]
        assert len(rr)==6
        vals=[]
        for I in combinations(rr,4):
            if direct:
                quartic=[(-1)**(4-i)*sum(reduce(lambda a,b:a*b,J,1)
                           for J in combinations(I,4-i))%pmod for i in range(5)]
            else:
                quartic=reduce(lambda f,x:[v%pmod for v in umul(f,[-x,1])],I,[1])
            value=sum(v*pow(i+1,-1,pmod)*pow(aa,i+1,pmod)
                      for i,v in enumerate(quartic))%pmod
            assert value
            vals.append(value)
        norm=reduce(lambda x,y:x*y%pmod,vals,1)
        assert len(vals)==15 and norm==expected[aa]
        print(f'Quadratic family {typ}, prime {pmod}, a={aa}: six distinct residual roots, 15 primitive values, product={norm}',flush=True)

print('All exact algebraic endpoint certificates passed.',flush=True)
