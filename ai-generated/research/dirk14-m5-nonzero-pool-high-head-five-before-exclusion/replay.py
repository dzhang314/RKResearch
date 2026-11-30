#!/usr/bin/env python3
"""Exact five-head flags, using cleared interpolation and coefficient arithmetic."""
from itertools import permutations
from math import isqrt,comb
from algebra import lin,div_z,integer_J,det_int,det_mod

D=[1,-27,225,-825,1485,-1287,429]
G=[0]+D
DEN=840
PPRIMES=(1237,1361,202751,202987)
L7=[(-1)**(7+k)*comb(7,k)*comb(7+k,k) for k in range(8)]
assert [56*c for c in D]==[i*L7[i] for i in range(1,8)]

class Poly:
    """One polynomial level; the coefficient ring can itself be Fp[t]."""
    def __init__(self,B=None,p=None):
        self.b=B;self.p=p if B is None else B.p;self.zero=()
        self.inner0=0 if B is None else B.zero
        self.inner1=1 if B is None else B.one
        self.one=(self.inner1,)
        self.x=(self.inner0,self.inner1)
    def cn(self,n):
        return self.trim([n%self.p if self.b is None else self.b.cn(n)])
    def basis(self,i):
        return (self.inner0,)*i+(self.inner1,)
    def trim(self,a):
        a=list(a)
        while a and a[-1]==self.inner0:a.pop()
        return tuple(a)
    def addc(self,a,b):
        return (a+b)%self.p if self.b is None else self.b.add(a,b)
    def mulc(self,a,b):
        return a*b%self.p if self.b is None else self.b.mul(a,b)
    def negc(self,a):
        return -a%self.p if self.b is None else self.b.neg(a)
    def invc(self,a):
        if self.b is None:return pow(a,-1,self.p)
        assert len(a)==1 and a[0]
        return self.b.cn(pow(a[0],-1,self.p))
    def elt(self,a,i):
        return a[i] if i<len(a) else self.inner0
    def add(self,a,b):
        return self.trim(self.addc(self.elt(a,i),self.elt(b,i))
                         for i in range(max(len(a),len(b))))
    def neg(self,a):
        return self.trim(self.negc(v) for v in a)
    def sub(self,a,b):
        return self.add(a,self.neg(b))
    def scl(self,a,c):
        return self.trim(self.mulc(v,c) for v in a)
    def mul(self,a,b):
        if not a or not b:return ()
        out=[self.inner0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                out[i+j]=self.addc(out[i+j],self.mulc(x,y))
        return self.trim(out)
    def ev(self,a,z):
        v=self.inner0
        z=z%self.p if self.b is None else self.b.cn(z)
        for x in reversed(a):v=self.addc(self.mulc(v,z),x)
        return v
    def div(self,a,b):
        assert b
        q=[self.inner0]*max(0,len(a)-len(b)+1);r=list(a)
        inv=self.invc(b[-1])
        for i in range(len(q)-1,-1,-1):
            q[i]=self.mulc(r[i+len(b)-1],inv)
            for j,c in enumerate(b):
                r[i+j]=self.addc(r[i+j],self.negc(self.mulc(q[i],c)))
        Q,R=self.trim(q),self.trim(r)
        assert len(R)<len(b) and self.add(self.mul(Q,b),R)==a
        return Q,R
    def prim(self,a):
        res=[self.inner0]
        for i,c in enumerate(a,1):
            inv=pow(i,-1,self.p)
            res.append(self.mulc(c,inv if self.b is None else self.b.cn(inv)))
        return self.trim(res)

def sylv(A,B,n,m,p):
    assert len(A)<=n+1 and len(B)<=m+1
    aa=(list(A)+[0]*(n+1-len(A)))[::-1]
    bb=(list(B)+[0]*(m+1-len(B)))[::-1]
    S=[[0]*i+aa+[0]*(m-i-1) for i in range(m)]
    S+=[[0]*i+bb+[0]*(n-i-1) for i in range(n)]
    v=det_int(S)
    w=det_mod(S,p)
    assert v%p==w
    return w

EXPECTED={1237:(308,817,53),1361:(384,579,1299),
          202751:(183224,99098,141430),202987:(37629,56917,20383)}
for p in PPRIMES:
    assert DEN%p and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    T=Poly(p=p); X=Poly(B=T)
    roots=[x for x in range(p) if not lin(D,x)%p]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    declared=[1,1,1];counts=0
    def tc(n):return T.cn(n)
    def xp(v):return X.trim(map(tc,v))
    def cut(a,u):
        q,r=div_z(a,u);assert r%p==0
        return [b%p for b in q]
    for th,A in permutations(roots,2):
        om=[u for u in roots if u not in (th,A)]
        P0=cut(cut(D,th),A);PB=[b*pow(429,-1,p)%p for b in P0]
        cards=[];W=[]
        for rho in om:
            Gq=cut(G,rho);pq=cut(PB,rho)
            d=lin(pq,rho)%p
            j=integer_J(Gq,A)*pow(DEN,-1,p)%p
            assert j==T.ev(T.prim(T.trim(Gq)),A)
            z=j*pow(lin(Gq,rho)%p,-1,p)%p
            assert z and d and (rho-th)%p
            cards.append(xp([b*pow(d,-1,p)%p for b in pq]))
            W.append(z*d*(rho-th)%p)
        pb=xp(PB);p0=xp(P0); x=X.x;xt=xp([-th,1]);h=X.mul(x,xt)
        assert all(T.ev(T.trim(P0),u) for u in (0,th,A))
        def lset(c,d):
            return [T.add(c,T.scl(d,rho)) for rho in om]
        def big(l,skip=None):
            Q=T.one
            for j,v in enumerate(l):
                if j!=skip:Q=T.mul(Q,v)
            return Q
        def U(l):
            out=X.zero
            for a,b,w in zip(cards,l,W):
                out=X.add(out,X.scl(a,T.scl(b,pow(w,-1,p))))
            return out
        def interp(J,l,extra=False):
            out=X.zero
            for j,(a,r,w) in enumerate(zip(cards,om,W)):
                v=T.mul(X.ev(J,r),big(l,j))
                out=X.add(out,X.scl(a,T.scl(v,w*(r if extra else 1)%p)))
            return out
        J0=X.prim(X.mul(h,pb))
        def homogeneous(c,d):
            l=lset(c,d);u=U(l)
            Ju=X.prim(X.mul(h,u))
            J2=X.prim(X.scl(X.mul(xt,X.sub(X.scl(pb,X.elt(u,0)),
                                              X.scl(u,tc(PB[0])))),tc(429)))
            B0,Bu,B2=[interp(g,l) for g in (J0,Ju,J2)]
            Q=X.elt(B2,3)
            W0=T.sub(T.mul(X.ev(J0,th),X.ev(Bu,th)),T.mul(X.ev(Ju,th),X.ev(B0,th)))
            return Q,W0
        qa,qb=homogeneous(T.x,T.one)
        assert max(len(qa),len(qb))<=5
        r1=sylv(qa,qb,4,4,p)
        assert r1,(p,th,A,"homogeneous quartics")
        ia,ib=homogeneous(T.one,T.zero)
        assert ia==tc(T.elt(qa,4)) and ib==tc(T.elt(qb,4)) and (ia or ib)
        declared[0]=declared[0]*r1%p

        uc=X.ev(U(lset(T.one,T.zero)),0)
        ud=X.ev(U(lset(T.zero,T.one)),0)
        assert len(uc)==1 and len(ud)<=1
        uc,ud=uc[0],T.elt(ud,0)
        c=T.scl(T.trim([PB[0],ud]),-pow(uc,-1,p)%p);d=T.x
        assert len(c)<=2
        l=lset(c,d);qq=X.add(pb,U(l))
        assert len(qq)==5 and qq[-1]==T.one and qq[0]==T.zero
        R3=qq[1:]
        assert len(R3)==4 and R3[-1]==T.one
        assert all(len(v)<=2 for v in R3)
        _,Pre=X.div(p0,R3)
        assert len(Pre)<=3 and all(len(v)<=3 for v in Pre)
        J1=X.prim(X.mul(h,R3));J2=X.prim(X.mul(h,Pre))
        assert J2[0]==T.zero
        def fit(J):
            B=interp(J,l,True)
            numer=X.sub(X.scl(J,big(l)),X.mul(R3,B))
            out,res=X.div(numer,p0)
            assert not res and len(out)<=3
            return out
        rj1,rj2=fit(J1),fit(J2[1:])
        a0=X.elt(rj1,0)
        a1=T.sub(T.scl(T.mul(X.ev(J1,th),X.ev(rj2,th)),th),
                 T.mul(X.ev(J2,th),X.ev(rj1,th)))
        assert len(a0)==6 and len(a1)==8,(p,th,A,"affine degree drop")
        assert all(len(v)<=6 for v in rj1) and all(len(v)<=7 for v in rj2)
        r2=sylv(a0,a1,5,7,p)
        assert r2,(p,th,A,"affine zero resultant")
        gcd=(a0,a1)
        while gcd[1]:gcd=(gcd[1],T.div(*gcd)[1])
        assert len(gcd[0])==1
        declared[1]=declared[1]*r2%p
        declared[2]=declared[2]*a0[-1]%p
        counts+=1
    assert counts==30
    print(p,counts,*declared)
    assert tuple(declared)==EXPECTED[p]
print("Integer Bareiss plus independent modular Sylvester and Euclidean algorithms agree.")
