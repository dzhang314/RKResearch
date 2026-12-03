"""Exact dyadic isolators for the four original diagonal factors, using Descartes and endpoint signs."""
from ast import literal_eval
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import re

r=Path(__file__).resolve().parent
s=r.parents[1]/'lean'/'RKCert'/'ReviewedNative'
names=[]; polys=[]
for i in (1,2):
    src=(s/f'SDIRK8ShortPencilData{i}.lean').read_text()
    for short,d in [('Three',3),('Twelve',12)]:
        label=f'pencil{short}{i}'
        arr=literal_eval(re.search('^def '+label+r' : ZP := (\[.*?\])$',src,re.M)[1])
        assert len(arr)==d+1 and arr[-1]
        names.append(label);polys.append(arr)

def val(f,a):
    t=0
    for z in reversed(f):t=t*a+z
    return t

def variations(a):
    signs=[q>0 for q in a if q]
    return sum(x!=y for x,y in zip(signs,signs[1:]))

def tay(f,a):
    # ascending coefficients of f(a+X), exactly
    return [sum(f[k]*comb(k,j)*a**(k-j)for k in range(j,len(f)))for j in range(len(f))]

def inside(f,a,b):
    # (1+x)^d f(a+(b-a)x/(1+x)), x>0 <=> a<t<b
    c=tay(f,a);d=len(c)-1;delta=b-a
    return variations([sum(c[j]*delta**j*comb(d-j,k-j)for j in range(k+1))for k in range(d+1)])

N=Q(16);tol=Q(1,512)
for name,f in zip(names,polys):
    assert val(f,0) and val(f,N)
    assert not variations([z*(-1)**i for i,z in enumerate(f)])
    assert not variations(tay(f,N))
print('Negative ray, 0, 16, and positive ray beyond 16: no roots of any original factor.')

roots=[];leaves=0
def divide(a,b,depth):
    global leaves
    assert depth<30 and all(val(f,t)for f in polys for t in (a,b))
    vs=[inside(f,a,b)for f in polys]
    if sum(vs)==0:
        leaves+=1
        return
    if sum(vs)==1 and b-a<=tol:
        j=vs.index(1)
        assert val(polys[j],a)*val(polys[j],b)<0
        for i,f in enumerate(polys):
            if i!=j:assert not vs[i]
        roots.append((a,b,j));leaves+=1
        return
    mid=(a+b)/2
    divide(a,mid,depth+1);divide(mid,b,depth+1)
divide(Q(0),N,0)
counts=[sum(k==i for a,b,k in roots)for i in range(4)]
assert counts==[3,6,3,6] and all(b<=l for (a,b,_),(l,r,_)in zip(roots,roots[1:]))
for a,b,j in roots:print(f'{names[j]}: ({a}, {b})')
print('Whole interval partition:',leaves,'terminal subintervals; per-factor distinct positive-root counts:',counts)
print('Total: 18 disjoint real roots in the necessary cover, not a count of tableaux or realized losses.')
