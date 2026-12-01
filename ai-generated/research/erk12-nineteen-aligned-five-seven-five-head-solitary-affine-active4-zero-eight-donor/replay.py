#!/usr/bin/env python3
"""Exact active-four numerical-zero arithmetic replay (python-flint)."""
from math import prod
from flint import fmpz_mod_poly_ctx,fq_default_ctx
Q=479
R=fmpz_mod_poly_ctx(Q)
S=tuple(x for x in range(Q) if (132*x**5-330*x**4+300*x**3-120*x*x+20*x-1)%Q==0)
assert S==(64,163,240,317,416)

def poly(rr):
    a=[1]
    for r in rr:
        b=[0]*(len(a)+1)
        for i,c in enumerate(a):b[i]-=r*c;b[i+1]+=c
        a=b
    return a
def ev(c,x):return sum(x**i*a for i,a in enumerate(c))
def jpoly(c,x,k=0): return sum((x**(i+k+1)/(i+k+1))*a for i,a in enumerate(c))
def interp(ps,vs,x):
    return sum(v*prod((x-q)/(p-q) for j,q in enumerate(ps) if i!=j)
               for i,(p,v) in enumerate(zip(ps,vs)))
def pool(nodes,mom):
    out=[]
    for i,d in enumerate(nodes):
        others=[r for j,r in enumerate(nodes) if j!=i]
        numerator=sum(a*b for a,b in zip(poly(others),mom))
        denominator=d*prod(d-r for r in others)
        out.append(numerator/denominator)
    return out
def norm(frac,E):
    return int(str(frac**((E.order()-1)//(Q-1))))%Q

def one(xi,fragment,P):
    E=fq_default_ctx(modulus=fragment)
    p=E.gen();t=p/2;z=E(xi)
    g=lambda w:ev(P,w)/ev(P,t)
    w4=poly((E.zero(),t,p,z))
    a,b,c=jpoly(w4,z),jpoly(w4,z,1),jpoly(w4,z,2)-jpoly(P,z,2)+p*jpoly(P,z,1)
    assert a*c-b*b and b
    u=c/b
    assert u and u!=t and u!=p and u!=z and g(u) and g(E.zero()) and g(p)==-4
    q1=lambda w:-t*t/2
    q2=lambda w:-t**3/3
    q3=lambda w:t**3*(w-p)/4
    mu=-t**3/5
    q=lambda i,a:[q1,q2,q3][i-1](a)
    def M(k,d):return d**(k+1)/(k+1)+g(d)*q(k,d)
    def K(s):return M(3,s)-3*t*M(2,s)+2*t*t*M(1,s)
    def mm(a,ns,w):return p*(t-a)*g(a)+sum(wt*(u-p)*g(u) for u,wt in zip(ns,w))
    X=K(u)
    n6=[t,p]; b6=pool(n6,[M(k,u) for k in range(1,3)])
    m6=mm(u,n6,b6)
    n7=[t,p,u]; b7=pool(n7,[M(k,E.zero()) for k in range(1,4)])
    m7=mm(E.zero(),n7,b7)
    q4u=(sum(w*v**4 for w,v in zip(b6,n6))-u**5/5-mu*m6)/g(u)
    q4z=interp([t,p,u],[-t**5/5,2*t**5/5,q4u],z)
    mfit=g(z)*interp([t,p,u,E.zero()],[E.zero(),-t*t,m6/g(u),m7/g(E.zero())],z)
    S4=z**5/5+g(z)*q4z+mu*mfit
    Y=S4-3*t*M(3,z)+2*t*t*M(2,z)-u*K(z)
    assert X and Y
    return [b,u,X,Y],[norm(x,E) for x in (b,u,X,Y)]

def records():
    for xi in S:
        P=poly([r for r in S if r!=xi])
        pol=R([(c*(1+4*pow(2**j,-1,Q))*4*pow(5,-1,Q))%Q for j,c in enumerate(P)])
        factors=pol.factor()[1]
        assert all(e==1 for f,e in factors)
        assert prod(f for f,e in factors)==pol
        out=[R(0)]*4
        norms=[]
        for f,e in factors:
            h=pol//f
            gcd,back,_=h.xgcd(f)
            assert gcd==R(1)
            crt=h*back%pol
            vals,checks=one(xi,f,P)
            assert all(checks)
            norms.append(checks)
            out=[(a+crt*R(b.to_list()))%pol for a,b in zip(out,vals)]
        invs=[]
        for f in out:
            gcd,back,_=f.xgcd(pol)
            assert gcd==R(1) and f*back%pol==R(1)
            invs.append(back%pol)
        def pad(a,n):
            v=[int(t) for t in a.coeffs()]
            return v+[0]*(n-len(v))
        yield xi,pad(pol,5),[pad(x,4) for x in out],[pad(x,4) for x in invs],norms

def main():
    rows=list(records())
    nprod=[prod(a[j] for r in rows for a in r[-1])%Q for j in range(4)]
    assert all(nprod)
    print("EXACT: both numerical-zero guards and masks over all ten fields, norm products",nprod)
    if "--json" in __import__("sys").argv:
        import json
        print(json.dumps(rows))


if __name__ == "__main__":
    main()
