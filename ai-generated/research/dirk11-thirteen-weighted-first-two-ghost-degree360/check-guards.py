"""Exact guard occupancy for the compact K2/K3 second-clock resultant."""
from fractions import Fraction
from flint import nmod_poly, fmpz_poly, fmpq_poly, fmpz, fmpq
import argparse
from itertools import combinations, permutations
from collections import Counter
from pathlib import Path
from math import isqrt
from hashlib import sha256
P=argparse.ArgumentParser()
P.add_argument('physical',type=Path)
P.add_argument('--place',type=int,nargs='+',help='prime followed by ascending monic modulus coefficients')
P.add_argument('--factor',type=int,choices=[30,60],required=True)
P.add_argument('--primes',type=int,nargs='+',default=[103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211])
a=P.parse_args()
assert sha256(a.physical.read_bytes()).hexdigest()=='cca80e9c7f47c2772b9bee4432710ce18ea4b6befaf41d07d8f8d31c849411a6'
g=fmpz_poly([fmpz(v) for v in a.physical.read_text().splitlines()])
facs=g.factor()[1]
assert sorted((f.degree(),m) for f,m in facs)==[(30,1),(60,1),(168,1),(360,1)]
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
def context_exact(mod):
    q=fmpq_poly(mod.coeffs())
    class B:
        def __init__(self,v):
            if isinstance(v,B):self.n=v.n
            elif isinstance(v,fmpq_poly):self.n=v%q
            else:
                f=Fraction(v);self.n=fmpq_poly([fmpq(f.numerator,f.denominator)])
        def __add__(self,v):return B(self.n+B(v).n)
        __radd__=__add__
        def __neg__(self):return B(-self.n)
        def __sub__(self,v):return self+-B(v)
        def __rsub__(self,v):return B(v)+-self
        def __mul__(self,v):return B(self.n*B(v).n)
        __rmul__=__mul__
        def __pow__(self,k):
            vv=B(1);aa=self
            while k:
                if k&1:vv*=aa
                k//=2
                if k:aa*=aa
            return vv
        def __truediv__(self,v):return self*B(v).inv()
        def inv(self):
            h,j,_=self.n.xgcd(q)
            assert h==1
            U=B(j);assert self*U==1
            return U
        def __eq__(self,v):return self.n==B(v).n
    return B,B(fmpq_poly([0,1]))
def matrix_rank(rows,prime):
    M=[list(rr) for rr in rows]; i=0
    for j in range(len(M[0])):
        u=next((q for q in range(i,len(M)) if M[q][j]),None)
        if u is None:continue
        M[i],M[u]=M[u],M[i]
        t=pow(M[i][j],-1,prime)
        M[i]=[v*t%prime for v in M[i]]
        for q in range(i+1,len(M)):
            t=M[q][j]
            if t:M[q]=[(a-t*b)%prime for a,b in zip(M[q],M[i])]
        i+=1
    return i
def polygcd(a,b,K):
    def tr(x):
        while x and not x[-1]!=0:x.pop()
        return x
    a=tr(a[:]);b=tr(b[:])
    while b:
        inv=b[-1].inv(); b=[c*inv for c in b]
        for k in range(len(a)-1,len(b)-2,-1):
            aa=a[k]
            if aa!=0:
                for j,v in enumerate(b):a[j+k-len(b)+1]-=aa*v
        a,b=b,tr(a)
    assert a and a[-1]==1
    return a
def exact_guard_gcd(f,d):
    B,z=context_exact(f)
    j4=[1,-14,56,-84,42]
    h0=[1,-18,84,-132,66];j5=[(2*h0[i-1] if i>0 else 0)-(h0[i] if i<5 else 0) for i in range(6)]
    hz=[(J4(z)*j5[i]-(J5(z)*j4[i] if i<5 else B(0)))*z**i for i in range(6)]
    assert sum(hz)==0
    hi=hz[5].inv()
    hh=[j*hi for j in divlin(hz,B(1))]
    Qext=Ext(hh[:4],B);Q=Qext.c; ca=Qext.gen()
    j0,j1,j2,_=divlin([Q(h) for h in hh],ca)
    P=Ext([-9*j0,(6*j1-9*j0)/2,(j1-3*j2-j0)/2],Q);p=P.gen();F=P.c
    D=p+6
    L=p*p*(F(j2)-p)-D*F(j0)
    H=12*L; Bs=3*L-p**3-p*D*F(j0)
    G=H if d==30 else Bs
    gn=G.norm()
    print('exact guard norm in ordinary quartic computed',d,flush=True)
    Qg=polygcd(hh,gn.v,B)
    expected={30:2,60:1}[d]
    assert len(Qg)==expected+1
    print('exact characteristic-zero distinct a support degree',len(Qg)-1,'for',('H' if d==30 else 'b*'),flush=True)
    return Qg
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
        csm, csl, csq=cm,cl,cq
        lA=[ds*bm*kk-(bm-H)*c for kk,c in zip([-bm,bm-bl,bl],[cm,cl,cq])]
        lB=[ds*bl*kk-(bl+H)*c for kk,c in zip([-bm,bm-bl,bl],[cm,cl,cq])]
        ll=[[lA[i],lB[i]] for i in range(3)]
        def mul(a,b):return [a[0]*b[0],a[0]*b[1]+a[1]*b[0],a[1]*b[1]]
        m=[mul(ll[2],ll[2]),mul(ll[1],ll[2]),mul(ll[1],ll[1]),mul(ll[0],ll[2]),mul(ll[0],ll[1]),mul(ll[0],ll[0])]
        w=[ws[0,1],-ws[0,2],ws[0,3],ws[1,2]-ws[0,3],-ws[1,3],ws[2,3]]
        phi=[sum(w0*co[i] for w0,co in zip(w,m)) for i in range(3)]
        if not geometry:return cs,phi,ll,None
        adj,dp=pg.adj()
        ah=adj*ht; ad=adj*delta
        assert all(dp*b0*ws[i,j]==ah.v[i]*ad.v[j]-ad.v[i]*ah.v[j] for i,j in pairs)
        return cs,phi,ll,(D,H,ell,mu,b0,T,t,pi,Sp,pg,dp,adj,ir,hc,delta,ht)
    OA=Ext(hh[:4],B);Q=OA.c;ca=OA.gen()
    sh=Sc(ca,Q); pnorm=pc(sh,Q)
    PP=Ext(pnorm,Q); p=PP.gen(); F=PP.c
    assert mod.degree()==1
    # In this full order the nested multiplication matrices retain all
    # p/a fibres; no rank-safe root recovered from guessed residue values.
    dh=ev([B(i)*hh[i] for i in range(1,5)],ca,Q)
    dp=3*p*p+2*F(pnorm[2])*p+F(pnorm[1])
    assert dh.norm()!=0 and dp.norm().norm()!=0 and ev(hh,B(1),B)!=0
    if d==30:
        assert (p*(p+6)).norm().norm()!=0
    cs,phi,_,_=state(ca,p,sh,F)
    rr=res(cs,phi,F)
    cols=[[v.n for ai in (rr*p**i*F(ca**j)).v for v in ai.v]
              for i in range(3) for j in range(4)]
    rk=matrix_rank(list(zip(*cols)),prime)
    assert rk=={30:10,60:11}[d]
    print('raw contact rank',rk,'on the whole 12-coordinate algebra at place',prime,list(map(int,mod.coeffs())),flush=True)
    return True
for f,m in facs:
    d=f.degree()
    if a.factor is not None and a.factor!=d:continue
    cand=[]
    if a.place is None:
        a.place={30:[103,100,1],60:[107,85,1]}[d]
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
    assert status
    Gq=exact_guard_gcd(f,d)
    print('closed by exact guard support and modular rank upper-bound on contact kernel',d,flush=True)
