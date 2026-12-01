#!/usr/bin/env python3
"""Degree-preserving exact full-rank active-four tap replay (python-flint)."""
from math import prod
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
import sys

PR=479
S=[a for a in range(PR) if (132*a**5-330*a**4+300*a**3-120*a**2+20*a-1)%PR==0]
assert S==[64,163,240,317,416] and 132*120 % PR
R0=fmpz_mod_poly_ctx(PR)

def poly(rr):
    a=[1]
    for r in rr:
        b=[0]*(len(a)+1)
        for i,c in enumerate(a):b[i]-=r*c;b[i+1]+=c
        a=b
    return a

def ev(c,x):return sum(x**i*a for i,a in enumerate(c))

def jpoly(c,x,k=0): return sum((x**(i+k+1)/(i+k+1))*a for i,a in enumerate(c))

def rem(num,den):
    r=list(num)
    for i in range(len(r)-1,len(den)-2,-1):
        x=r[i]
        for j,c in enumerate(den):r[i-(len(den)-1)+j]=r[i-(len(den)-1)+j]-x*c
    return r[:len(den)-1]

def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):c[i+j]+=u*v
    return c

def interp(ps,vs,x):
    return sum(v*prod((x-q)/(p-q) for j,q in enumerate(ps) if i!=j)
               for i,(p,v) in enumerate(zip(ps,vs)))

def interp_coeff(ps,vs):
    out=[0]*len(ps)
    for i,p in enumerate(ps):
        others=[a for j,a in enumerate(ps) if i!=j]
        m=vs[i]/prod(p-a for a in others)
        for j,b in enumerate(poly(others)):out[j]+=m*b
    return out

def pool(nodes,mom):
    out=[]
    for i,d in enumerate(nodes):
        others=[r for j,r in enumerate(nodes) if j!=i]
        numerator=sum(a*b for a,b in zip(poly(others),mom))
        denominator=d*prod(d-r for r in others)
        out.append(numerator/denominator)
    return out

def one(xi,fragment,P):
    E=fq_default_ctx(modulus=fragment)
    K=fq_default_poly_ctx(E)
    class Fr:
        def __init__(self,n,d=1):
            n,d=K(n),K(d)
            if not d: raise ValueError('zero denominator')
            g=n.gcd(d)
            n,d=n//g,d//g
            l=d.leading_coefficient()
            self.n=n/l
            self.d=d/l
        def __add__(self,u):
            u=fr(u)
            return Fr(self.n*u.d + u.n*self.d,self.d*u.d)
        __radd__=__add__
        def __neg__(self):return Fr(-self.n,self.d)
        def __sub__(self,u):return self+(-fr(u))
        def __rsub__(self,u):return fr(u)+(-self)
        def __mul__(self,u):
            u=fr(u)
            return Fr(self.n*u.n,self.d*u.d)
        __rmul__=__mul__
        def __truediv__(self,u):
            u=fr(u)
            return Fr(self.n*u.d,self.d*u.n)
        def __rtruediv__(self,u):return fr(u)/self
        def __pow__(self,s):return Fr(self.n**s,self.d**s)
        def __repr__(self):return f'({self.n})/({self.d})'
    def fr(u):return u if isinstance(u,Fr) else Fr(u)

    p,t,z=fr(E.gen()),fr(E.gen()/2),fr(xi)
    P=[fr(a) for a in P]
    g=lambda w:ev(P,w)/ev(P,t)
    w4=poly((fr(0),t,p,z))
    a,b,c=jpoly(w4,z),jpoly(w4,z,1),jpoly(w4,z,2)-jpoly(P,z,2)+p*jpoly(P,z,1)
    assert (a*c-b*b).n and p.n and (p-z).n and (t-z).n and ev(P,t).n
    x=fr(K.gen())
    y=(b*x-c)/(a*x-b)
    q1=lambda w:-t*t/2
    q2=lambda w:-t**3/3
    q3=lambda w:t**3*(w-p)/4
    mu=-t**3/5
    q=lambda i,a:[q1,q2,q3][i-1](a)
    def M(k,d):return d**(k+1)/(k+1)+g(d)*q(k,d)
    def mm(a,ns,w):return p*(t-a)*g(a)+sum(wt*(u-p)*g(u) for u,wt in zip(ns,w))
    N6=[t,p];U6=pool(N6,[M(j,x) for j in range(1,3)]);m6=mm(x,N6,U6)
    N7=[t,p,x];U7=pool(N7,[M(j,y) for j in range(1,4)]);m7=mm(y,N7,U7)
    q4x=(sum(u*d**4 for d,u in zip(N6,U6))-x**5/5-mu*m6)/g(x)
    q4z=interp([t,p,x],[-t**5/5,2*t**5/5,q4x],z)
    gM=interp_coeff([t,p,x,y],[fr(0),-t*t,m6/g(x),m7/g(y)])
    fit=g(z)*ev(gM,z)
    N8=[t,p,x,y];U8=pool(N8,[M(j,z) for j in range(1,4)]+[z**5/5+g(z)*q4z+mu*fit])
    act=mm(z,N8,U8)
    f1=act-fit
    qh=poly((fr(0),t,p,x,y,z))
    mg=mul([a/ev(P,t) for a in P],gM)
    f2=jpoly(rem(mg,qh),z)+(jpoly(P,z,1)-p*jpoly(P,z))*gM[0]/(p*ev(P,t)) + 4*t*t*jpoly(P,z,1)/(3*p*ev(P,t))

    L=a*x-b
    N=b*x-c
    Gy=L**4*g(y)
    assert Gy.d==K(1)
    DM=x*g(x)*Gy*(N-x*L)
    assert DM.d==K(1) and DM.n.degree()==11
    assert (DM*x*N*L).n.degree()==14
    F1=DM*x*N*L*f1
    F2=DM*f2
    assert F1.d==F2.d==K(1)
    assert F1.n.degree()==17 and F2.n.degree()==13
    G,U,V=F1.n.xgcd(F2.n)
    assert G==K(1) and U*F1.n+V*F2.n==K(1)
    assert U.degree()<13 and V.degree()<17
    return F1.n,F2.n,U,V

def records():
    for xi in S:
        P=poly([r for r in S if r!=xi])
        G=R0([(c*(1+4*pow(2**j,-1,PR))*4*pow(5,-1,PR))%PR for j,c in enumerate(P)])
        factors=G.factor()[1]
        assert all(e==1 for f,e in factors)
        assert sum(f.degree() for f,e in factors)==4
        assert prod(f for f,e in factors)==G
        out=[]
        for j,deg in enumerate((17,13,12,16)):
            out.append([R0(0) for _ in range(deg+1)])
        for f,_ in factors:
            h=G//f
            g,I,_=h.xgcd(f)
            assert g==R0(1)
            e=(h*I)%G
            a=one(xi,f,P)
            for coeffs,r in zip(a,out):
                for j,v in enumerate(coeffs):
                    r[j]=(r[j]+e*R0(v.to_list()))%G
        # Invert the leading coefficients in the common quartic factor ring.
        units=[]
        for r in out[:2]:
            dd,bb,_=r[-1].xgcd(G)
            assert dd==R0(1) and (r[-1]*bb)%G==R0(1)
            units.append(bb%G)
        def pad(a,n):
            a=[int(z) for z in a.coeffs()]
            assert len(a)<=n
            return a+[0]*(n-len(a))
        yield xi,pad(G,5),[[pad(a,4) for a in l] for l in out],[pad(u,4) for u in units]

if __name__=="__main__":
    R=list(records())
    print("EXACT: 5 Jacobi reductions and 10 quartic field factors; full 17/13 degrees; Bezout all 1.")
    if "--json" in sys.argv:
        import json
        print(json.dumps(R))
