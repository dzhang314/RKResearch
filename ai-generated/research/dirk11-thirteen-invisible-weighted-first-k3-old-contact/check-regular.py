"""Whole-factor genuine old proper-clock contact and exact cofactor replay."""
from fractions import Fraction
from flint import nmod_poly, fmpz_poly, fmpz
import argparse
from itertools import combinations, permutations
from collections import Counter
from pathlib import Path
from math import isqrt
from hashlib import sha256
P=argparse.ArgumentParser()
P.add_argument('physical',type=Path)
P.add_argument('--place',type=int,nargs='+',help='prime followed by ascending monic modulus coefficients')
P.add_argument('--factor',type=int,choices=[1140],default=1140)
P.add_argument('--primes',type=int,nargs='+',default=[103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211])
a=P.parse_args()
if a.place is None:a.place=[109,27,1]
assert sha256(a.physical.read_bytes()).hexdigest()=='676831cd17df1ddf2f0110e89285da862177a2f3b9a38b733896e3b08ea47d89'
g=fmpz_poly([fmpz(v) for v in a.physical.read_text().splitlines()])
facs=g.factor()[1]
assert sorted((f.degree(),m) for f,m in facs)==[(30,1),(60,1),(1140,1)]
def det(M):
    if len(M)==1:return M[0][0]
    return sum((-1)**j*e*det([[v for k,v in enumerate(row) if k!=j] for row in M[1:]])
               for j,e in enumerate(M[0]))
def Ext(conf,base):
    n=len(conf)
    class E:
        def __init__(self,v):self.v=v
        @staticmethod
        def c(t):return t if isinstance(t,E) else E([base(t)]+[base(0)]*(n-1))
        @staticmethod
        def gen():return E([base(0),base(1)]+[base(0)]*(n-2))
        def __add__(self,t):return E([a+b for a,b in zip(self.v,E.c(t).v)])
        __radd__=__add__
        def __neg__(self):return E([-a for a in self.v])
        def __sub__(self,t):return self+-E.c(t)
        def __rsub__(self,t):return E.c(t)+-self
        def __mul__(self,t):
            w=E.c(t).v
            if not any(w[j]!=0 for j in range(1,n)):return E([v*w[0] for v in self.v])
            if not any(self.v[j]!=0 for j in range(1,n)):return E([self.v[0]*v for v in w])
            arr=[base(0)]*(2*n-1)
            for i,v in enumerate(self.v):
                if v==0:continue
                for j,b in enumerate(w):
                    if b!=0:arr[i+j]+=v*b
            for i in range(2*n-2,n-1,-1):
                if arr[i]!=0:
                    for j in range(n):
                        if conf[j]!=0:arr[i-n+j]-=arr[i]*conf[j]
            return E(arr[:n])
        __rmul__=__mul__
        def __pow__(self,k):
            s=E.c(1);v=self
            while k:
                if k&1:s*=v
                k//=2
                if k:v*=v
            return s
        def __eq__(self,v):return self.v==E.c(v).v
        def matr(self):return list(zip(*[(self*E.gen()**j).v for j in range(n)]))
        def adj(self):
            m=self.matr()
            co=[(-1)**j*det([[v for k,v in enumerate(row) if k!=j] for row in m[1:]]) for j in range(n)]
            return E(co),sum(x*y for x,y in zip(m[0],co))
        def norm(self):return det(self.matr())
        def inv(self):
            u,d=self.adj()
            v=u*E.c(d.inv())
            assert self*v==1
            return v
        def __truediv__(self,t):return self*E.c(t).inv()
    return E
def ev(co,r,cast):
    out=cast(co[-1])
    for c in reversed(co[:-1]):out=out*r+cast(c)
    return out
def divlin(co,r):
    v=co[:]
    for k in range(len(v)-1,0,-1):v[k-1]+=r*v[k]
    return v[1:]
def res_terms(n,m):
    M=[[0]*(n+m) for _ in range(n+m)]
    for row in range(m):
        for i in range(n+1):M[row][row+n-i]=i+1
    for row in range(n):
        for i in range(m+1):M[row+m][row+m-i]=n+i+2
    ex=Counter()
    for pp in permutations(range(n+m)):
        if not all(M[i][j] for i,j in enumerate(pp)):continue
        h=[0]*(n+m+2)
        for i,j in enumerate(pp):h[M[i][j]-1]+=1
        ex[tuple(h)]+=(-1)**sum(pp[i]>pp[j] for i in range(n+m) for j in range(i+1,n+m))
    return {k:v for k,v in ex.items() if v}
TERMS=res_terms(3,2)
def res(c,d,F):
    powers=[[v**j for j in range(4)] for v in list(c)+list(d)]
    s=F(0)
    for ex,k in TERMS.items():
        t=F(k)
        for i,j in enumerate(ex):
            if j:t*=powers[i][j]
        s+=t
    return s
def J4(x):return 42*x**4-84*x**3+56*x*x-14*x+1
def J5(x):return (2*x-1)*(66*x**4-132*x**3+84*x*x-18*x+1)
def context(prime,mod):
    if mod.degree()==1:
        zval=(-int(mod[0]))%prime
        class B:
            def __init__(self,v):
                if isinstance(v,B):self.n=v.n
                else:
                    u=Fraction(v);self.n=u.numerator*pow(u.denominator,-1,prime)%prime
            def __add__(self,v):return B(self.n+B(v).n)
            __radd__=__add__
            def __neg__(self):return B(-self.n)
            def __sub__(self,v):return self+-B(v)
            def __rsub__(self,v):return B(v)+-self
            def __mul__(self,v):return B(self.n*B(v).n)
            __rmul__=__mul__
            def __pow__(self,k):return B(pow(self.n,k,prime))
            def __truediv__(self,v):return self*B(v).inv()
            def inv(self):
                if self.n==0:raise ValueError('nonunit residue')
                return B(pow(self.n,-1,prime))
            def __eq__(self,v):return self.n==B(v).n
            def __str__(self):return str(self.n)
        return B,B(zval)
    class B:
        def __init__(self,v):
            if isinstance(v,B):self.n=v.n
            elif isinstance(v,nmod_poly):self.n=v%mod
            else:
                u=Fraction(v);self.n=nmod_poly([u.numerator*pow(u.denominator,-1,prime)%prime],prime)
        def __add__(self,v):return B(self.n+B(v).n)
        __radd__=__add__
        def __neg__(self):return B(-self.n)
        def __sub__(self,v):return self+-B(v)
        def __rsub__(self,v):return B(v)+-self
        def __mul__(self,v):return B(self.n*B(v).n)
        __rmul__=__mul__
        def __pow__(self,k):return B(self.n.pow_mod(k,mod))
        def __truediv__(self,v):return self*B(v).inv()
        def inv(self):
            h,j,_=self.n.xgcd(mod)
            if h!=1:raise ValueError('nonunit residue')
            return B(j)
        def __eq__(self,v):return self.n==B(v).n
        def __str__(self):return str(self.n)
    return B,B(nmod_poly([0,1],prime))
def recover(v,c,n,K):
    M=list(zip(*v.matr()))
    # A nonzero zeroth cofactor gives both rank at least n-1 and
    # the actual normalized left-kernel row [1,x,...,x^(n-1)].
    for rows in combinations(range(n),n-1):
        L=[M[i] for i in rows]
        cof=[(-1)**i*det([[w for k,w in enumerate(rr) if k!=i] for rr in L]) for i in range(n)]
        if cof[0]==0:continue
        t=cof[1]/cof[0]
        assert ev(c+[K(1)],t,K)==0
        assert ev(v.v,t,K)==0
        return t,rows
    raise ValueError('cofactor rank loss '+str(n))
def run(prime,mod,d):
    assert prime>11 and all(prime%i for i in range(2,1+isqrt(prime)))
    B,z=context(prime,mod); z.inv()
    j4=[1,-14,56,-84,42]
    # Use product coefficient check, not a hardcoded Jacobi convention.
    h0=[1,-18,84,-132,66];j5=[(2*h0[i-1] if i>0 else 0)-(h0[i] if i<5 else 0) for i in range(6)]
    hz=[(J4(z)*j5[i]-(J5(z)*j4[i] if i<5 else B(0)))*z**i for i in range(6)]
    assert sum(hz)==0
    hh=[j/hz[5] for j in divlin(hz,B(1))]
    def Sc(x,K):
        return divlin([K(t) for t in hh],x)
    def pc(S,K):return [-K(9)*S[0],(K(6)*S[1]-K(9)*S[0])/2,(S[1]-K(3)*S[2]-S[0])/2]
    def state(apos,p,sh,K,geometry=False):
        s0,s1,s2=map(K,sh[:3]);D=p+6
        L=p*p*(s2-p)-(p+6)*s0
        H=12*L; ell=3*L-p**3; mu=p*(p+6)*s0; b0=ell-mu
        ds=10*(2*p+3)
        bm=-mu;bl=ell
        cm=-2*p*bm;cl=(8*p+6)*bm-2*p*bl+p*H;cq=(8*p+6)*bl-p*H
        cs=[cm*(bm-H)+ds*bm*bm,cm*(bl+H)+cl*(bm-H)-ds*(bm*bm-2*bm*bl),
           cl*(bl+H)+cq*(bm-H)-ds*(2*bm*bl-bl*bl),cq*(bl+H)-ds*bl*bl]
        TConf=[-s0,s0-s1,s1-s2,s2-1]
        T=Ext(TConf,K);t=T.gen();Q=T.c
        pi=t*(Q(D)*t*t+Q(p*D)*t+Q(p*p)); Sp=ev(sh,t,Q)
        pg=Q(b0)*pi+Q(D*p**3)*Sp
        def ir(x,C,k=0):return sum(C(sh[i])*x**(i+2+k)/(i+2+k) for i in range(4))
        def hc(x,C):return x*J4(C(K(z))*x)
        ht=hc(t,Q);delta=ir(t,Q)-ir(t,Q,1)
        pi_mat=pi.matr(); hs=Sp.v;ws={}
        pairs=list(combinations(range(4),2))
        for i,j in pairs:
            j0,j1=[v for v in range(4) if v not in (i,j)]
            x=K(0)
            for k,l in pairs:
                i0,i1=[v for v in range(4) if v not in (k,l)]
                a0=pi_mat[i0][j0];a1=pi_mat[i0][j1];b0x=pi_mat[i1][j0];b1=pi_mat[i1][j1]
                x+=((-1)**(i+j+k+l))*(ht.v[k]*delta.v[l]-ht.v[l]*delta.v[k])*(b0*(a0*b1-a1*b0x)+D*p**3*((a0-a1)*hs[i1]+hs[i0]*(b1-b0x)))
            ws[i,j]=x
        def phi(q,Z):
            w01,w02,w03,w12,w13,w23=[Z(ws[i,j]) for i,j in pairs]
            return [w01+w02*q+w03*q*q,w02+(w03+w12)*q+w13*q*q,w03+w13*q+w23*q*q]
        QE=Ext([s0,s1,s2],K);qx=QE.gen();Cq=QE.c
        rho=res([Cq(t) for t in cs],phi(qx,Cq),Cq)
        if not geometry:return cs,phi,rho,None
        adj,dp=pg.adj()
        ah=adj*ht; ad=adj*delta
        assert all(dp*b0*ws[i,j]==ah.v[i]*ad.v[j]-ad.v[i]*ah.v[j] for i,j in pairs)
        return cs,phi,rho,(D,H,ell,mu,b0,T,t,pi,Sp,pg,dp,adj,ir,hc,delta,ht)
    OA=Ext(hh[:4],B);Q=OA.c;ca=OA.gen()
    sh=Sc(ca,Q); pnorm=pc(sh,Q)
    PP=Ext(pnorm,Q); p=PP.gen(); F=PP.c
    cs,phf,rel,_=state(ca,p,sh,F)
    rr0=rel.norm().norm()
    aa,ar=recover(rr0,hh[:4],4,B)
    sh=Sc(aa,B)
    pnorm=pc(sh,B); PP=Ext(pnorm,B);p=PP.gen();F=PP.c
    cs,phf,rel,_=state(aa,p,sh,F)
    pp,pr=recover(rel.norm(),pnorm,3,B)
    cs,phf,rel,d0=state(aa,pp,sh,B,True)
    # The old q is recovered in the same field before forming the
    # literal r-filter or either actual second-ghost placement.
    qq,qr=recover(rel,sh[:3],3,B)
    phi=phf(qq,B)
    if cs[3]==0:
        print('f3 nonunit residue; a,p =',aa,pp,flush=True)
        raise ValueError('first leader in residue')
    Rco=[t/cs[3] for t in cs[:3]]
    RR=Ext(Rco,B);r=RR.gen()
    rr,rg=recover(ev(phi,r,RR.c),Rco,3,B)
    D,H,ell,mu,b0,T,t,pi,Sp,pg,dp,adj,ir,hc,delta,ht=d0
    if dp==0:
        print('Pgamma determinant nonunit residue; a,p,r =',aa,pp,rr,flush=True)
        raise ValueError('Pgamma nonunit residue')
    Q=T.c; PgInv=adj*Q((D*b0)/dp)
    ell=ell/H; mu=mu/H; r=rr;p=pp
    kap=p**3/b0; b=lambda x:x*ell-mu
    c=lambda x:(((8*p+6)*x-2*p)*b(x)-p*x*(x-1))/(10*(2*p+3))
    k=-ir(t,Q)*PgInv
    Aa=ht*PgInv; O0=-ir(t,Q,1)*PgInv; M=t**6/6+Q(p)*t**5/5+Q(p*p/D)*t**4/4; OR=M*PgInv
    ep=ev((O0-k).v,r,B)/ev(Aa.v,r,B); nu=(ev(OR.v,r,B)-b(r)-(r*r-1)*c(r)/b(r))/ev(Aa.v,r,B)
    G=O0-k-Q(ep)*Aa;L=OR-Q(nu)*Aa
    assert ev(G.v,r,B)==0 and ev(G.v,qq,B)==0
    gq=divlin(G.v,qq)
    if phi[-1]==0:raise ValueError('quadratic contact leader nonunit in residue')
    assert all(phi[j]*gq[-1]==gq[j]*phi[-1] for j in range(3))
    a3=G.v[3];l3=L.v[3]
    if a3==0:raise ValueError('Gamma leader nonunit in residue')
    def fun(v):return det(list(zip(delta.v,ht.v,(t*ht).v,v.v)))
    def mark(j):
        zt=t**(5+j)/((4+j)*(5+j))+Q(p)*t**(4+j)/((3+j)*(4+j))+Q(p*p/D)*t**(3+j)/((2+j)*(3+j))
        return fun(zt)
    i0,i1,i2=map(mark,range(3))
    re=fun((1-t)*ir(t,Q));de=fun(t*delta)
    e0=a3*(-i2+r*i1+kap*(1-r)*re)-(1-l3)*de
    e1=a3*(i1-r*i0-kap*(1-r)*re)
    q=-phi[1]/phi[2]-r
    GG=divlin(G.v,r)
    assert ev(GG,qq,B)==0 and ev(GG,q,B)==0
    c0,c1,c2=[c(B(0)),(((8*p+6)*b(B(0))-2*p*ell+p)/(10*(2*p+3))),(((8*p+6)*ell-p)/(10*(2*p+3)))]
    assert k.v[3]==0
    cm=(r-1)*kap
    mark=[-r*c0-cm*k.v[0]-L.v[0],
          -c0-r*c1+cm*(k.v[0]-k.v[1])-L.v[1],
          -mu-c1-r*c2+cm*(k.v[1]-k.v[2])-L.v[2],
          ell-c2+cm*k.v[2]-L.v[3]]
    assert ev(mark,r,B)==0
    mark=divlin(mark,r)
    data=[(e0+e1*z1,ev(mark,z1,B)) for z1 in [qq,q]]
    print('degree',d,'place',prime,list(map(int,mod.coeffs())),'row minors',ar,pr,qr,rg,flush=True)
    print('a,p,old,r =',aa,pp,qq,rr,'other ghost',q,'actual s=old or s=other, residues',[(str(v1),str(v2)) for v1,v2 in data],flush=True)
    return all(v1!=0 or v2!=0 for v1,v2 in data)
for f,m in facs:
    d=f.degree()
    if a.factor is not None and a.factor!=d:continue
    cand=[]
    if a.place:
        p0,*q=a.place
        mod=nmod_poly(q,p0)
        fr=nmod_poly([int(c%p0) for c in f.coeffs()],p0)
        assert fr.degree()==d and (fr%mod)==0 and mod.factor()[1]==[(mod,1)]
        cand=[(p0,mod)]
    else:
        for p0 in a.primes:
            ff=nmod_poly([int(c%p0) for c in f.coeffs()],p0)
            if ff.degree()!=d:continue
            cand.extend((p0,mod) for mod,ee in ff.factor()[1] if ee==1 and mod.degree()<=2)
    status=False
    for p0,mod in cand:
        print('try',d,p0,list(map(int,mod.coeffs())),flush=True)
        try:status=run(p0,mod,d)
        except (ValueError,ZeroDivisionError) as e:print('failed',str(e),flush=True)
        if status:break
    print('closed by full factor',d,status,flush=True)
