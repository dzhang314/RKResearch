#!/usr/bin/env python3
"""Independent denominator-cleared rooted verification of the literal tower JSON."""
from fractions import Fraction as F
from functools import reduce
from itertools import product
from math import gcd,lcm
from pathlib import Path
import argparse,json,time

BASIS=list(product(range(2),range(2),range(3))) # a,g,R degrees
ID={e:i for i,e in enumerate(BASIS)}
zero=(0,)*12
one=(1,)+(0,)*11

def lcms(xs):return reduce(lcm,xs,1)
def integral(xs):
    xs=tuple(xs)
    assert all(x.denominator==1 for x in xs)
    return tuple(int(x)for x in xs)
def value(x):return F(x)

def integralize(D):
    r,g,a=(D["relations"][k]for k in ("R","g","a"))
    r=list(map(value,r));g=[list(map(value,z))for z in g]
    a=[[list(map(value,z))for z in q]for q in a]
    assert r[-1]==1 and g[-1]==[1,0,0] and a[-1]==[[1,0,0],[0,0,0]]
    sr=lcms(z.denominator for z in r)
    rg=tuple(int(z*sr**(3-i))for i,z in enumerate(r[:-1]))
    assert all(F(u)==z*sr**(3-i)for i,(u,z)in enumerate(zip(rg,r)))
    g=[[v/sr**k for k,v in enumerate(row)]for row in g]
    sg=lcms(z.denominator for row in g for z in row)
    gg=[integral(z*sg**(2-i)for z in row)for i,row in enumerate(g[:-1])]
    a=[[[v/(sg**j*sr**k)for k,v in enumerate(rr)]for j,rr in enumerate(q)]for q in a]
    sa=lcms(v.denominator for q in a for z in q for v in z)
    aa=[integral(v*sa**(2-i)for row in q for v in row)for i,q in enumerate(a[:-1])]
    def scores(x):
        return tuple(value(x[i][j][k])/(sa**i*sg**j*sr**k)for i,j,k in BASIS)
    A=[[scores(z) for z in row]for row in D["A"]]
    b=[scores(z)for z in D["b"]]
    clocks=[scores(z)for z in D["clocks"]]
    denom=lcms(z.denominator for row in A+ [b,clocks]for q in row for z in q)
    paint=lambda q:integral(z*denom for z in q)
    return (rg,gg,aa),denom,[[paint(z)for z in row]for row in A],[paint(z)for z in b],[paint(z)for z in clocks],scores(D["normalized_order11_bush_defect"])

class Ring:
    def __init__(self,rel):
        R,G,A=rel
        from functools import lru_cache
        @lru_cache(None)
        def reduce(i,j,k):
            if i>=2:
                a=[0]*12
                for l in range(2):
                   for n,v in enumerate(A[l]):
                       if not v:continue
                       u,w=divmod(n,3)
                       for z,t in enumerate(reduce(i-2+l,j+u,k+w)):a[z]-=v*t
                return tuple(a)
            if j>=2:
                a=[0]*12
                for l in range(2):
                    for n,v in enumerate(G[l]):
                        if not v:continue
                        for z,t in enumerate(reduce(i,j-2+l,k+n)):a[z]-=v*t
                return tuple(a)
            if k>=3:
                a=[0]*12
                for l,v in enumerate(R):
                    if not v:continue
                    for z,t in enumerate(reduce(i,j,k-3+l)):a[z]-=v*t
                return tuple(a)
            a=[0]*12;a[ID[i,j,k]]=1;return tuple(a)
        T=[[reduce(i+a,j+b,k+c)for a,b,c in BASIS]for i,j,k in BASIS]
        self.T=T
        self.sparse=[[(i,j,[(k,t)for k,t in enumerate(T[i][j])if t])
              for j in range(12)]for i in range(12)]
    def mul(self,a,b):
        if not any(a) or not any(b):return zero
        if len(a)==1:return tuple(a[0]*x for x in b)
        if len(b)==1:return tuple(x*b[0] for x in a)
        c=[0]*12
        Ta=self.sparse
        for i,x in enumerate(a):
            if not x:continue
            for _,j, ls in Ta[i]:
                y=b[j]
                if not y:continue
                q=x*y
                for k,t in ls:c[k]+=q*t
        return tuple(c)
    def mult_left(self,x):
        return tuple(self.mul(x,tuple(int(i==j)for i in range(12)))for j in range(12))

def add(a,b):return tuple(x+y for x,y in zip(a,b))
def coeff_mult(mat,x):
    c=[0]*12
    for k,v in enumerate(x):
        if v:
            for j,w in enumerate(mat[k]):
                if w:c[j]+=w*v
    return tuple(c)
def modular_unit(R,x,p):
    m=[[y%p for y in z] for z in R.mult_left(tuple(y%p for y in x))]
    for i in range(12):
        q=next((q for q in range(i,12)if m[q][i]),None)
        if q is None:return False
        m[i],m[q]=m[q],m[i]
        a=pow(m[i][i],-1,p)
        for j in range(i+1,12):
            z=m[j][i]*a%p
            if z:m[j]=[(v-z*w)%p for v,w in zip(m[j],m[i])]
    return True

def replay(path):
    data=json.loads(Path(path).read_text())
    rel,D,A,b,c,defect=integralize(data)
    assert len(A)==len(b)==len(c)==15 and all(len(q)==15 for q in A)
    assert all(A[i][j]==zero for i in range(15)for j in range(i,15))
    assert all(reduce(add,A[i],zero)==c[i] for i in range(15))
    R=Ring(rel)
    A=[[(j,R.mult_left(A[i][j])) for j in range(i) if A[i][j]!=zero]for i in range(15)]
    B=[R.mult_left(z) for z in b]
    update=lambda j,w:reduce(add,(coeff_mult(m,w[k])for k,m in A[j]),zero)
    weight=lambda u:reduce(add,(coeff_mult(m,w)for m,w in zip(B,u)),zero)
    sizes=[1]; gamma=[1]; prof=[[one]*15]; actions={}; clock=[D**i for i in range(12)]
    print("strict tableau and actual clocks; common scale decimal digits",len(str(D)),flush=True)
    def child(index):
        if index not in actions:
            actions[index]=[update(j,prof[index])for j in range(15)]
        return actions[index]
    def gen(total,start,end):
        if total==0:yield ()
        else:
            for i in range(start,end):
                if sizes[i]>total:break
                for r in gen(total-sizes[i],i,end):yield (i,)+r
    def order_check(t):
        w=weight(prof[t])
        assert w[0]*gamma[t]==clock[sizes[t]] and all(x==0 for x in w[1:]),(t,sizes[t],w[:2])
    order_check(0)
    T={}
    for p in range(2,11):
        n=len(sizes)
        for node in gen(p-1,0,n):
            g=p
            q=None
            for i in node:
                g*=gamma[i]
                if q is None:q=child(i)
                else:q=[R.mul(x,y)for x,y in zip(q,child(i))]
            prof.append(q);sizes.append(p);gamma.append(g)
            order_check(len(sizes)-1)
        T[p]=len(sizes)-n
        print("order",p,"ordinary rooted count",T[p],flush=True)
    assert len(sizes)==1205
    q=child(0)
    y=[one]*15
    for _ in range(10):y=[R.mul(x,z)for x,z in zip(y,q)]
    u=weight(y)
    a=(11*u[0]-D**11,)+tuple(11*z for z in u[1:])
    assert tuple(F(v,D**11)for v in a)==defect and any(a)
    # A nonzero determinant of multiplication by the cleared bush proves
    # invertibility over the original rational algebra, not just nonzero.
    ps=[101,103,107,109,113,127,131,137,139,149,151,157,163,
        167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257]
    cert=next((p for p in ps if modular_unit(R,a,p)),None)
    assert cert is not None
    print("all 1,205 exact order-through-ten conditions; unit bush determinant detected mod",cert,flush=True)
if __name__=="__main__":
    replay(__import__('sys').argv[1])
