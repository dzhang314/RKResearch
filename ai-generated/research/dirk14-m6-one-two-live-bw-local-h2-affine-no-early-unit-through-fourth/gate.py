#!/usr/bin/env python3
"""Exact retained affine h2, charged numeric zero before the fourth."""
from math import comb,isqrt
from fractions import Fraction as Q
from sys import argv
from hashlib import sha256

class NotUnit(ArithmeticError): pass

def trim(x):
    x=list(x)
    while x and not x[-1]: x.pop()
    return x
def add(a,b):
    a,b=list(a),list(b)
    for j,u in enumerate(b):
        if j==len(a): a.append(u)
        else: a[j]+=u
    return trim(a)
def neg(a): return [-v for v in a]
def sub(a,b): return add(a,neg(b))
def scale(a,k): return trim(v*k for v in a)
def mul(a,b):
    if not a or not b:return []
    out=[a[0]*0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):out[i+j]+=u*v
    return trim(out)
def ev(a,x):
    z=x*0
    for u in reversed(a): z=z*x+u
    return z
def prim(a):return [a[0]*0]+[v/(j+1) for j,v in enumerate(a)]
def derive(a):return [j*a[j] for j in range(1,len(a))]
def hull(x):
    a=[x[0]*0+1]
    for v in x:a=mul(a,[-v,v*0+1])
    return a
def qr(a,b):
    a=trim(a);b=trim(b)
    if not b:raise NotUnit
    inv=1/b[-1];q=[inv*0]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        k=len(a)-len(b);z=a[-1]*inv
        q[k]=z
        a=sub(a,[inv*0]*k+scale(b,z))
    return trim(q),a
def interp(x,v,newton):
    R=x[0].R
    if newton:
        vals=list(v)
        for j in range(1,len(x)):
            for k in range(len(x)-1,j-1,-1):
                vals[k]=(vals[k]-vals[k-1])/(x[k]-x[k-j])
        r=[vals[-1]]
        for w,f in reversed(list(zip(x[:-1],vals[:-1]))): r=add(mul(r,[-w,R(1)]),[f])
        return r
    out=[]
    for i,w in enumerate(x):
        f=hull(x[:i]+x[i+1:]);out=add(out,scale(f,v[i]/ev(f,w)))
    return out
def solve(p,rows,rhs):
    n=len(rows); a=[[v%p for v in row]+[b%p] for row,b in zip(rows,rhs)]
    for k in range(n):
        i=next((i for i in range(k,n) if a[i][k]),None)
        if i is None: raise NotUnit
        a[k],a[i]=a[i],a[k]
        d=pow(a[k][k],-1,p)
        a[k][k:]=[v*d%p for v in a[k][k:]]
        for i in range(n):
            if i!=k and a[i][k]:
                d=a[i][k]
                a[i][k:]=[(x-d*y)%p for x,y in zip(a[i][k:],a[k][k:])]
    out=[r[-1] for r in a]
    assert all(sum(x*y for x,y in zip(r,out))%p==b%p for r,b in zip(rows,rhs))
    return out

class Ring:
    def __init__(self,p,B=None,g=None,direct=False):
        self.p=p; self.B=B; self.g=g; self.direct=direct
        self.n=1 if B is None else len(g)-1
        self.d=1 if B is None else self.n*B.d
        if B is not None: assert self.n>0 and g[-1]==B(1)
    def __call__(self,x):
        if isinstance(x,E) and x.R is self:return x
        return E(self,x)
    def red(self,a):
        r=list(a)
        while len(r)>self.n:
            b=r.pop(); i=len(r)-self.n
            if b:
                for j in range(self.n):r[i+j]-=b*self.g[j]
        return tuple(r+[self.B(0)]*(self.n-len(r)))
    def e(self):
        if self.B is None: raise ValueError
        return self([self.B(0),self.B(1)])
    def flat(self,x):
        if self.B is None:return [x.v]
        return [u for v in x.v for u in self.B.flat(v)]
    def unflat(self,y):
        if self.B is None:return self(y[0])
        return self([self.B.unflat(y[i:i+self.B.d]) for i in range(0,len(y),self.B.d)])
    def try_unit_euclid(self,a):
        u,v=self.g,trim(a.v); x,y=[],[self.B(1)]
        while v:
            q,r=qr(u,v)
            u,v=v,r
            x,y=y,sub(x,mul(q,y))
        if len(u)!=1:raise NotUnit
        out=self(scale(x,1/u[0]))
        if out*a!=self(1):raise NotUnit
        return out
    def unit(self,a):
        if not a:raise NotUnit
        if self.B is None:return self(pow(a.v,-1,self.p))
        if not self.direct:
            try:return self.try_unit_euclid(a)
            except NotUnit:pass
        n=self.d
        cols=[self.flat(a*self.unflat([int(j==i) for j in range(n)])) for i in range(n)]
        x=self.unflat(solve(self.p,list(zip(*cols)),[1]+[0]*(n-1)))
        assert a*x==self(1)
        return x

class E:
    __slots__=("R","v")
    def __init__(self,R,v):
        self.R=R
        if R.B is None:
            if isinstance(v,Q): v=v.numerator*pow(v.denominator,-1,R.p)
            self.v=int(v)%R.p
        else:
            self.v=R.red([R.B(x) for x in v] if isinstance(v,(list,tuple)) else [R.B(v)])
    def __bool__(self):return bool(self.v) if self.R.B is None else any(self.v)
    def __eq__(self,q):return self.v==self.R(q).v
    def __add__(self,q):
        R=self.R;q=R(q)
        return R(self.v+q.v) if R.B is None else R([u+v for u,v in zip(self.v,q.v)])
    __radd__=__add__
    def __neg__(self):return self.R(-self.v if self.R.B is None else [-x for x in self.v])
    def __sub__(self,q):return self+-self.R(q)
    def __rsub__(self,q):return self.R(q)+-self
    def __mul__(self,q):
        R=self.R;q=R(q)
        return R(self.v*q.v) if R.B is None else R(mul(self.v,q.v))
    __rmul__=__mul__
    def __truediv__(self,q):return self*self.R.unit(self.R(q))
    def __rtruediv__(self,q):return self.R(q)*self.R.unit(self)
    def __pow__(self,n):
        if n<0:return (1/self)**(-n)
        R=self.R;x=R(1);b=self
        while n:
            if n%2:x=x*b
            b=b*b;n//=2
        return x

def comp_aff(f,a,b,direct):
    R=a.R
    if direct: return trim([sum((f[i]*comb(i,j)*a**(i-j)*b**j for i in range(j,len(f))),R(0)) for j in range(len(f))])
    out=[]
    for c in reversed(f):out=add(mul(out,[a,b]),[c])
    return out

def pure_cover(x,F,L,direct):
    R=x[0].R;N=len(x);P=[R(0)]+hull(x)
    I0=prim(P);I1=prim([R(0)]+P)
    v=[];w=[]
    for t in x:
        a=ev(L,t)
        if not a:raise NotUnit
        d=a*a/(t*ev(F,t))
        v.append(d*ev(I1,t));w.append(d*ev(I0,t))
    V=interp(x,v,direct);W=interp(x,w,direct)
    assert len(W)<=N-1,("unearned previous fit",N,len(W))
    if direct:
        raw=sub(mul(mul(L,L),sub(I1,[R(0)]+I0)),mul([R(0)]+F,sub(V,[R(0)]+W)))
    else:
        raw=add(sub(mul(mul(L,L),I1),mul([R(0)]+F,V)),
                [R(0)]+sub(mul([R(0)]+F,W),mul(mul(L,L),I0)))
    C,rem=qr(raw,P)
    assert not rem and len(C)<=5,(N,len(raw),len(C),len(rem))
    return C

D=[1,-27,225,-825,1485,-1287,429]

def qcheck(p,direct):
    # The two recurrences test different scalar contacts:
    #  * quartic from the pure p5 input at all four kept contacts;
    #  * literal x-charge vs an ordinary p4 source.
    assert p>14 and p%429 and all(p%k for k in range(2,isqrt(p)+1))
    fixed=[t for t in range(p) if sum(d*pow(t,i,p) for i,d in enumerate(D))%p==0]
    rr=[r for r in range(p) if (3*r*r-7*r+3)%p==0]
    assert len(fixed)==6 and len(rr)==2 and 0 not in fixed and 1 not in fixed
    Fp=Ring(p,direct=direct)
    assert scale(hull(list(map(Fp,fixed))),Fp(429))==list(map(Fp,D))
    assert scale(hull(list(map(Fp,rr))),Fp(3))==list(map(Fp,[3,-7,3]))
    count=0;dig=sha256()
    for t0 in fixed:
        t=Fp(t0); Z=1-t
        f=hull([Fp(i) for i in fixed if i!=t0])
        assert len(f)==6 and f[-1]==Fp(1) and bool(Z)
        for r0 in rr:
            r=Fp(r0)
            H=r*r-4*r+1
            D0=(2*r-1)*(2-r)
            for a in (r,r-1,r+1,H,D0,5*r*r-14*r+5):
                assert a!=Fp(0)
            s=-r*(r+1)/H
            assert s==3*(1+r)/5 and len({1,r0,s.v,0})==4
            ell0=[r*(r+1)/(5*D0),-6*(1-r)**2/(5*D0)]
            assert ell0[0]==s
            first=[Fp(1),r,s]
            p3=[Fp(0),r,-1-r,Fp(1)]
            phi=prim(p3)
            f0,f1,f2=[ev(phi,x) for x in first]
            assert f0 and f1 and f2
            pp4=mul(p3,[-s,Fp(1)])
            assert sub(prim(pp4),mul([Fp(0),ell0[1]],phi))==scale([Fp(0)]+pp4,-H/(10*D0))
            cf=[comp_aff(f,Fp(1),-Z*w,direct) for w in first]
            G=add(add(scale(cf[0],(s-r)*f1*f2),scale(cf[1],(1-s)*f0*f2)),scale(cf[2],(r-1)*f0*f1))
            assert len(G)==6,("scale",p,t0,r0)
            A0=Ring(p,Fp,scale(G,1/G[-1]),direct=direct)
            A=A0.e();first=list(map(A0,first))
            ff=comp_aff(list(map(A0,f)),A0(1),-A0(Z)*A,direct)
            L=interp(first[:2],[ev(ff,first[0])/A0(f0),ev(ff,first[1])/A0(f1)],direct)
            assert len(L)==2
            assert ev(L,first[2])*A0(f2)==ev(ff,first[2]),("third",p,t0,r0)
            xc=1/A
            for a in [ev(L,xc),L[1],ev(L,A0(0))]+[ev(L,z)*ev(ff,z) for z in first]:
                assert (1/a)*a==A0(1)
            E4=pure_cover(first,ff,L,direct)
            assert len(E4)==5,("fourth degree",p,t0,r0)
            q4=scale(E4,1/E4[-1])
            B=Ring(p,A0,q4,direct=direct); w=B.e()
            H3=hull(first); p4=[A0(0)]+H3
            Pbase=interp(first,[A0(f0),A0(f1),A0(f2)],direct)
            if direct:
                # Genuine undivided fourth fit, evaluated as physical
                # scalar polynomial after choosing the literal fourth.
                LL=list(map(B,L)); FF=list(map(B,ff)); BB=list(map(B,Pbase))
                Hb=list(map(B,H3)); p4b=list(map(B,p4))
                eb=ev(LL,w); hw=ev(Hb,w); fw=ev(FF,w)
                assert 1/(w*eb*hw*fw)*(w*eb*hw*fw)==B(1)
                k=(fw/eb-ev(BB,w))/hw
                P=add([B(0)]+BB,scale(p4b,k)); ip=prim(P)
                xx=list(map(B,first))
                V=interp(xx,[ev(LL,z)**2*ev(ip,z)/(z*ev(FF,z)) for z in xx],True)
                direct_read=eb**2*ev(ip,w)-w*fw*ev(V,w)
                assert direct_read * (1/direct_read)==B(1)
                read=eb*direct_read/(w*hw)
            else:
                # Coefficient version: first remove genuine earlier
                # hull factors, then test the original full quotient.
                P0=prim([A0(0)]+Pbase); P1=prim(p4)
                a2=[ev(L,z)**2/(z*ev(ff,z)) for z in first]
                V=interp(first,[v*ev(P0,z) for v,z in zip(a2,first)],False)
                W=interp(first,[v*ev(P1,z) for v,z in zip(a2,first)],False)
                assert W==scale(L,A0(ell0[1]))
                J2,e=qr(sub(ff,mul(L,Pbase)),H3)
                assert not e and len(J2)<=3
                term0=sub(mul(mul(L,L),P0),mul([A0(0)]+ff,V))
                term1=sub(mul(mul(L,L),P1),mul([A0(0)]+ff,W))
                test,e=qr(add(mul(L,term0),mul(J2,term1)),p4)
                assert not e and len(test)<=6
                read=ev(list(map(B,test)),w)
            assert read*(1/read)==B(1),(p,t0,r0)
            for pp in (A0.flat(ev(L,xc)),[g.v for g in G],
                       [x for u in q4 for x in A0.flat(u)],B.flat(read)):
                for value in pp:dig.update(int(value).to_bytes(4,"big"))
            count+=1
    assert count==12
    print(f"{p}: {count} complete fixed fibres, full scale/fourth degrees 5/4, shared pole and independent fourth contact both units; {dig.hexdigest()}.")

if __name__=="__main__":
    assert argv[1:] in ([],["direct"])
    for p in (2591,202751): qcheck(p,bool(argv[1:]))

