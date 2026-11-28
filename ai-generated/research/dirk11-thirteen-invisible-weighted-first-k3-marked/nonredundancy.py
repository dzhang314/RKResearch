"""Strictness of the new actual second marker relative to the compact old K3 gates.

This is a Hensel lift of formal clock equations, not an RK tableau.
All scout operations over a small field are exact. The final jet check computes
the Jacobian of the rational characteristic-zero residuals using unit inverses.
"""
import argparse
from fractions import Fraction
from flint import nmod_poly
arg=argparse.ArgumentParser()
arg.add_argument('--primes',type=int,nargs='+',default=[103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293])
arg.add_argument('--witness',type=int,nargs=6)
args=arg.parse_args()
def det(m):
    if len(m)==1:return m[0][0]
    return sum((-1)**i*m[0][i]*det([[p for j,p in enumerate(rr) if j!=i] for rr in m[1:]]) for i in range(len(m)))
J4=[1,-14,56,-84,42]
def ev(co,x):
    out=0
    for k in reversed(co):out=out*x+k
    return out
def divlin(co,r):
    v=co[:]
    for k in range(len(v)-1,0,-1):v[k-1]+=r*v[k]
    return v[1:]
def invp(a,b):
    g,v,w=a.xgcd(b)
    if g!=1:raise ValueError("nonunit polynomial")
    return v
def scout(prime):
    pn=lambda x:nmod_poly(x,prime)
    x=pn([0,1]); j4=pn(J4); j5=(2*x-1)*pn([1,-18,84,-132,66]); ip=lambda q:pow(int(q),-1,prime)
    polyprim=lambda p,k:pn([0]*k+[int(p[i])*ip(__import__('math').prod(i+j for j in range(1,k+1))) for i in range(p.degree()+1)])
    for z in range(2,prime):
        if not j4(z) or j5(z)==j4(z) or j5(z)==-j4(z):continue
        hc=(j5(z*x)*j4(z)-j4(z*x)*j5(z))//(x-1)
        if hc.degree()!=4:continue
        hc*=ip(hc[4])
        if hc.gcd(hc.derivative())!=1 or hc(0)==0 or hc(1)==0 or hc(ip(z))==0:continue
        for a,_ in hc.roots():
            a=int(a);S=hc//(x-a);t4=(x-1)*S;rr=x*S
            s0,s1,s2=(int(S[i]) for i in range(3))
            h=x*j4(z*x);hp=h%t4
            Ir=polyprim(rr,1);j=polyprim(x*rr,1);dd=Ir-j;d=dd%t4
            fun=lambda q:det([[int(col[i]) for col in [d,hp,(x*hp)%t4,q%t4]] for i in range(4)])%prime
            re=fun((1-x)*Ir);de=fun(x*d)
            ph=pn([-9*s0,(6*s1-9*s0)*ip(2),(s1-3*s2-s0)*ip(2),1])
            for p,_ in ph.roots():
                p=int(p)
                if not all(x%prime for x in [p,p+6,2*p+3,p+1,p+2,4*p+3]):continue
                P=x*(x*x+p*x+p*p*ip(p+6))
                hb=12*(p*p*(s2-p)-(p+6)*s0)%prime
                if not hb:continue
                lam=p**3*ip(hb)%prime
                ell=(ip(4)-lam)%prime
                if ell==0 or ell==prime-1:continue
                mu=p*(p+6)*s0*ip(hb)%prime
                B=ell*x-mu;b1=int(B(1))
                if not b1 or not mu:continue
                C=(((8*p+6)*x-2*p)*B-p*x*(x-1))*ip(10*(2*p+3))
                if not C(1):continue
                f=C*(B+x-1)-(x-1)*B*B
                if f.degree()!=3 or f.gcd(f.derivative())!=1:continue
                kap=lam*ip(b1)%prime
                pg=P+kap*S
                try: iv=invp(pg,t4)
                except ValueError:continue
                A=(h*iv)%t4;Or=(-j*iv)%t4;T=(polyprim(x*x*P,1)*iv)%t4;K=(-Ir*iv)%t4
                assert K.degree()<=2
                i0,i1,i2=[fun(polyprim(x**k*P,2)) for k in range(3)]
                for r0,_ in f.roots():
                    r=int(r0)
                    if r in (0,1,a,ip(z)) or S(r)==0 or not B(r) or not A(r) or not K(r):continue
                    d0=int(C(r))*ip(B(r))%prime
                    if not d0:continue
                    eps=int((Or-K)(r))*ip(A(r))%prime;g=Or-K-eps*A
                    nu=int((T-B)(r)-(r*r-1)*d0)*ip(A(r))%prime;la=T-nu*A
                    if g.degree()!=3 or g.gcd(g.derivative())!=1:continue
                    g3=int(g[3]);l3=int(la[3])
                    e0=(g3*(-i2+r*i1+kap*(1-r)*re)-(1-l3)*de)%prime
                    e1=g3*(i1-r*i0-kap*(1-r)*re)%prime
                    if not e1:continue
                    s=-e0*ip(e1)%prime
                    if s==r or g(s)!=0:continue
                    t=(-int(g[2])*ip(g3)-r-s)%prime
                    if t in (s,r):continue
                    marked=int(s*s*B(s)-(s+r)*C(s)+(r-1)*(s-1)*kap*K(s)-la(s))%prime
                    if not marked:continue
                    print('scout full distinct old formal tuple',prime,z,a,p,r,s,'third',t,'marker',marked,flush=True)
                    if jets(prime,z,a,p,r,s):return True
    return False

def jets(prime,z0,a0,p0,r0,s0):
    n=5
    assert prime>11 and all(prime%d for d in range(2,1+__import__('math').isqrt(prime)))
    class J:
        def __init__(self,v,d=None):
            if isinstance(v,J):self.v=v.v;self.d=v.d
            else:
                f=Fraction(v);self.v=(f.numerator*pow(f.denominator,-1,prime))%prime
                self.d=(0,)*n if d is None else d
        def __add__(self,a):
            a=J(a);return J(self.v+a.v,tuple((u+v)%prime for u,v in zip(self.d,a.d)))
        __radd__=__add__
        def __neg__(self):return J(-self.v,tuple(-j%prime for j in self.d))
        def __sub__(self,a):return self+-J(a)
        def __rsub__(self,a):return J(a)+-self
        def __mul__(self,a):
            a=J(a);return J(self.v*a.v,tuple((u*a.v+v*self.v)%prime for u,v in zip(self.d,a.d)))
        __rmul__=__mul__
        def inv(self):
            t=pow(self.v,-1,prime);return J(t,tuple(-t*t*j%prime for j in self.d))
        def __truediv__(self,a):return self*J(a).inv()
        def __rtruediv__(self,a):return J(a)*self.inv()
        def __pow__(self,n):
            if n==0:return J(1)
            return J(pow(self.v,n,prime),tuple(n*pow(self.v,n-1,prime)*u%prime for u in self.d))
    def cls(l):
        class PP:
            def __init__(self,data):self.l=[J(t) for t in data]
            @staticmethod
            def c(a):return a if isinstance(a,PP) else PP([a])
            def __add__(self,b):
                b=PP.c(b);c=[]
                for i in range(max(len(self.l),len(b.l))):c.append(self[i]+b[i])
                return PP(c)
            __radd__=__add__
            def __getitem__(self,i):return self.l[i] if i<len(self.l) else J(0)
            def __neg__(self):return PP([-a for a in self.l])
            def __sub__(self,b):return self+-PP.c(b)
            def __rsub__(self,b):return PP.c(b)+-self
            def __mul__(self,b):
                b=PP.c(b);t=[J(0)]*(len(self.l)+len(b.l)-1)
                for i,x in enumerate(self.l):
                    for j,y in enumerate(b.l):t[i+j]+=x*y
                return PP(t)
            __rmul__=__mul__
            def __pow__(self,n):
                t=PP([1])
                for _ in range(n):t*=self
                return t
            def __truediv__(self,v):return self*J(v).inv()
            def val(self,t):return ev(self.l,t)
            def rem(self,g):
                h=self.l[:];d=len(g.l)-1
                assert g[d].v==1 and not any(g[d].d)
                for j in range(len(h)-1,d-1,-1):
                    for i in range(d):h[i+j-d]-=h[j]*g[i]
                return PP((h+[J(0)]*d)[:d])
            def prim(self,k):
                from math import prod
                return PP([0]*k+[u/prod(i+j for j in range(1,k+1)) for i,u in enumerate(self.l)])
        return PP
    PP=cls(J); c=PP.c; X=PP([0,1]); j4=PP(J4); j5=(2*X-1)*PP([1,-18,84,-132,66])
    z,a,p,r,s=[J(t,tuple(int(i==j) for j in range(n))) for i,t in enumerate([z0,a0,p0,r0,s0])]
    Xz=X*z
    compose=lambda v:sum((Xz**i*e for i,e in enumerate(v.l)),PP([0]))
    nH=compose(j5)*j4.val(z)-compose(j4)*j5.val(z)
    hh=PP(divlin(nH.l,J(1)))/nH[5]
    E0=hh.val(a)
    S=PP(divlin(hh.l,a));j0,j1,j2=[S[i] for i in range(3)]
    E1=p**3+(j1-3*j2-j0)*p*p/2+(6*j1-9*j0)*p/2-9*j0
    D=p+6;P=X*(X**2+X*p+c(p*p/D))
    H=12*(p*p*(j2-p)-D*j0)
    lam=p**3/H;ell=Fraction(1,4)-lam;mu=p*D*j0/H
    B=X*ell-mu
    C=((X*(8*p+6)-2*p)*B-X*(X-1)*p)/(10*(2*p+3))
    F=C*(B+X-1)-(X-1)*B**2
    E2=F.val(r)
    kap=lam/B.val(J(1));G=P+S*kap
    T4=(X-1)*S
    cols=[(G*X**i).rem(T4).l for i in range(4)]
    matr=list(zip(*cols))
    adj=[(-1)**j*det([[v for i,v in enumerate(row) if i!=j] for row in matr[1:]]) for j in range(4)]
    DG=sum(a*b for a,b in zip(matr[0],adj))
    inv=PP(adj)/DG
    if (inv*G).rem(T4)[0].v != 1:raise ValueError('bad inverse')
    hc=X*compose(j4)
    R=X*S;IR=R.prim(1);Z=(X*R).prim(1);delta=IR-Z
    K=(-IR*inv).rem(T4);A=(hc*inv).rem(T4);O=(-Z*inv).rem(T4);M=(X**2*P).prim(1);T=(M*inv).rem(T4)
    br=B.val(r); dr=C.val(r)/br
    eps=(O-K).val(r)/A.val(r)
    nu=(T-B).val(r)/A.val(r)-(r*r-1)*dr/A.val(r)
    g=O-K-A*eps;l=T-A*nu
    fun=lambda p:det(list(zip(*(v.rem(T4).l for v in [delta,hc,X*hc,p]))))
    i0,i1,i2=[fun((X**k*P).prim(2)) for k in range(3)]
    re=fun((1-X)*IR);de=fun(X*delta)
    e0=g[3]*(-i2+r*i1+kap*(1-r)*re)-(1-l[3])*de
    e1=g[3]*(i1-r*i0-kap*(1-r)*re)
    E3=e0+e1*s
    E4=g.val(s)
    marked=s*s*B.val(s)-(s+r)*C.val(s)+(r-1)*(s-1)*kap*K.val(s)-l.val(s)
    es=[E0,E1,E2,E3,E4]
    assert all(v.v==0 for v in es)
    Jmat=[v.d for v in es];detJ=det(Jmat)%prime
    assert marked.v!=0
    assert all(j.v for j in [z,z-1,j4.val(z),j5.val(z)-j4.val(z),j5.val(z)+j4.val(z),
        a,a-1,a-1/z,D,p,2*p+3,p+1,p+2,4*p+3,H,ell,ell+1,mu,B.val(J(1)),C.val(J(1)),
        DG,F[3],br,dr,A.val(r),K.val(r),g[3],e1,r,r-1,r-a,r-1/z,S.val(r),s-r])
    third=-g[2]/g[3]-r-s
    assert third.v not in (r.v,s.v)
    assert g.val(third).v==0
    pi=P*D
    mark_source=((X-1)*pi.prim(2)-2*pi.prim(3))*(H*br)-pi.prim(3)*(H*(r-1))
    Wg=G*(D*H*B.val(J(1)))
    hfun=lambda Q:det(list(zip(*(j.rem(T4).l for j in [hc,delta,mark_source,Wg*Q]))))
    v=hfun(X-r); uu=hfun(X*(X-r))
    assert v.v!=0
    cmixed=(v*e0+uu*e1).v
    assert cmixed!=0
    print('direct compact second recovery uses v,u =',v.v,uu.v,'and rejects the old lift with mixed numerator',cmixed,flush=True)
    print('five-jet audit independent values',tuple(v.v for v in es),'marker',marked.v,'determinant',detJ,flush=True)
    if detJ!=0:
        print('nonredundancy witness',prime,z0,a0,p0,r0,s0,flush=True)
        print('J =',Jmat,flush=True)
        return True
    return False
if args.witness is None:
    assert any(scout(p) for p in args.primes), 'no full-rank formal witness in declared list'
else:
    assert jets(*args.witness)
