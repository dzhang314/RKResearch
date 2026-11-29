"""Exact whole-fibre first/second-clock recovery on the compact K2/K3 projection."""
from fractions import Fraction
from flint import nmod_poly, fmpz_poly, fmpz
import argparse, json
from itertools import combinations, permutations
from collections import Counter
from pathlib import Path
from math import isqrt
from hashlib import sha256
P=argparse.ArgumentParser()
P.add_argument('physical',type=Path)
P.add_argument('--place',type=int,nargs='+',help='prime followed by ascending monic modulus coefficients')
P.add_argument('--clock-field-audit',action='store_true',help='print structured data at a simple degree-one place')
P.add_argument('--whole-mod',type=int,help='use the entire squarefree clock algebra modulo this prime')
P.add_argument('--clock-seed',type=Path,help='with --whole-mod, export simple clock roots in the quotient')
P.add_argument('--factor',type=int,choices=[168,360],required=True)
P.add_argument('--primes',type=int,nargs='+',default=[103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211])
a=P.parse_args()
if a.whole_mod is not None and (a.place is not None or a.factor!=360):
    P.error('--whole-mod requires D360 and replaces --place')
if a.clock_seed is not None and a.whole_mod is None:
    P.error('--clock-seed requires --whole-mod')
if a.place is None:a.place={168:[103,24,1],360:[109,66,1]}[a.factor]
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
def recover(v,c,n,K):
    M=list(zip(*v.matr()))
    # A nonzero zeroth cofactor gives both rank at least n-1 and
    # the actual normalized left-kernel row [1,x,...,x^(n-1)].
    for rows in combinations(range(n),n-1):
        L=[M[i] for i in rows]
        cof=[(-1)**i*det([[w for k,w in enumerate(rr) if k!=i] for rr in L]) for i in range(n)]
        if cof[0]==0:continue
        try:t=cof[1]/cof[0]
        except ValueError:continue
        assert ev(c+[K(1)],t,K)==0
        assert ev(v.v,t,K)==0
        return t,rows,cof[0]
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
    cs,phi,_,_=state(ca,p,sh,F)
    rel=res(cs,phi,F)
    rr0=rel.norm()
    aa,ar,acof=recover(rr0,hh[:4],4,B)
    sh=Sc(aa,B)
    pnorm=pc(sh,B); PP=Ext(pnorm,B);p=PP.gen();F=PP.c
    cs,phi,_,_=state(aa,p,sh,F)
    pp,pr,pcof=recover(res(cs,phi,F),pnorm,3,B)
    cs,phi,ll,d0=state(aa,pp,sh,B,True)
    if cs[3]==0:
        print('f3 nonunit residue; a,p =',aa,pp,flush=True)
        raise ValueError('first leader in residue')
    Rco=[t/cs[3] for t in cs[:3]]
    RR=Ext(Rco,B);r=RR.gen()
    rr,rg,rcof=recover(ev(phi,r,RR.c),Rco,3,B)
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
    l0,l1,l2=[ev(v,r,B) for v in ll]
    r0=-(l1+l2*r)/l2
    assert ev([l0,l1,l2],r,B)==0 and ev([l0,l1,l2],r0,B)==0
    assert ev(G.v,r,B)==0 and ev(G.v,r0,B)==0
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
    q=-G.v[2]/G.v[3]-r-r0
    m= r0*r0*b(r0)-(r0+r)*c(r0)+(r-1)*(r0-1)*kap*ev(k.v,r0,B)-ev(L.v,r0,B)
    e=e0+e1*r0
    if not a.whole_mod:
        print('degree',d,'place',prime,list(map(int,mod.coeffs())),'row minors',ar,pr,rg,flush=True)
    ps=kap*ev(k.v,r0,B)
    qsr=b(r0)-ps
    dr=c(r)/b(r)
    Ks=r0*(r0*b(r0)-c(r0))-ev(L.v,r0,B)-qsr*(r*b(r)-c(r))
    comm=ev(Aa.v,r,B)*Ks-ev(Aa.v,r0,B)*(1-r)*dr*dr
    if a.whole_mod:
        # These are polynomial congruences in the whole degree-d algebra,
        # not just evaluations at the prime's linear places.
        assert d==360 and m==0 and e==0 and comm==0
        # The two marked ghosts and third ghost are pairwise separated
        # even over this product ring, not just at rational residue places.
        for guard in (aa, p, r-r0, q-r, q-r0):
            guard.inv()
        print(f'Whole degree-{d} quotient modulo {prime}: three surplus ghost markers vanish; ghost differences units.',flush=True)
        if a.clock_seed is not None:
            def simple(co,x):
                ev([j*t for j,t in enumerate(co)][1:],x,B).inv()
            simple(hh,aa)
            simple(pnorm+[B(1)],pp)
            simple(cs,r)
            simple([l0,l1,l2],r0)
            simple(G.v,q)
            def coeffs(v):return list(map(int,v.n.coeffs()))
            a.clock_seed.write_text(json.dumps(dict(prime=prime, modulus=list(map(int,mod.coeffs())),
                roots=dict(zip(('a','p0','r','s','tau'),map(coeffs,(aa,pp,r,r0,q)),strict=True))),
                separators=(',',':'))+'\n')
            print('All five successive root derivatives are units in the full clock algebra.',flush=True)
    else:
        print('a,p,r,s,remaining Gamma root =',aa,pp,r,r0,q,'second mark',m,'K3 affine',e,'Γ(a)',ev(G.v,aa,B),'actual K(XV) second residual',comm,flush=True)
    if a.clock_field_audit:
        assert mod.degree()==1
        if d==360: assert m==0 and e==0 and comm==0
        print("CLOCK_FIELD",json.dumps(dict(prime=prime,z=int(str(z)),S=list(map(lambda v:int(str(v)),sh)),
            params=list(map(lambda v:int(str(v)),(aa,pp,r,r0,q))),
            cofactors=list(map(lambda v:int(str(v)),(acof,pcof,rcof)))),sort_keys=True),flush=True)
    if d==168:assert m!=0
    return True
for f,m in facs:
    d=f.degree()
    if a.factor is not None and a.factor!=d:continue
    cand=[]
    if a.whole_mod:
        p0=a.whole_mod
        mod=nmod_poly([int(c%p0) for c in f.coeffs()],p0)
        assert mod.degree()==d and mod.gcd(mod.derivative())==1
        mod=mod*pow(int(mod[d]),-1,p0)
        cand=[(p0,mod)]
    elif a.place:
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
        print('try',d,p0,('whole clock algebra' if a.whole_mod else list(map(int,mod.coeffs()))),flush=True)
        try:status=run(p0,mod,d)
        except (ValueError,ZeroDivisionError) as e:print('failed',str(e),flush=True)
        if status:break
    assert status
    print(('excluded by true H1' if d==168 else 'exact recovery verified; no exclusion claimed'),d,flush=True)
