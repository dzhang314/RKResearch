#!/usr/bin/env python3
"""Exact-channel replay of native MPFR implicit RK stage-value solves.

All stored rational/quadratic tableaux and reference stage solves are exact
algebraic calculations; input coefficients are rounded only once to q bits.
True-flow references use directed MPFR elementary-function enclosures.
No model inventory count: these deliberately parameterized diagnostic tests
use existing linear relaxation/rotation, nonnormal, multiscale, and forcing
mechanisms. The common dense pivoted stage-value solve is one implementation.
"""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations,product
from math import sqrt
import json,hashlib,sys
import gmpy2 as g
Q=g.mpq
ZERO=Q(0); ONE=Q(1)
FORMATS=(11,24,53,113)
REF_BITS=768

class Alg:
    """Exact a+b sqrt(D); rational specialization has b=0."""
    __slots__=("a","b","D")
    def __init__(self,a=0,b=0,D=2):
        self.a,self.b,self.D=Q(a),Q(b),D
    def cv(self,x):
        if isinstance(x,Alg):
            assert x.D==self.D
            return x
        return Alg(x,0,self.D)
    def __add__(self,x):
        x=self.cv(x);return Alg(self.a+x.a,self.b+x.b,self.D)
    __radd__=__add__
    def __neg__(self):return Alg(-self.a,-self.b,self.D)
    def __sub__(self,x):return self+(-self.cv(x))
    def __rsub__(self,x):return self.cv(x)-self
    def __mul__(self,x):
        x=self.cv(x)
        return Alg(self.a*x.a+self.D*self.b*x.b,self.a*x.b+self.b*x.a,self.D)
    __rmul__=__mul__
    def __truediv__(self,x):
        x=self.cv(x); d=x.a*x.a-self.D*x.b*x.b
        assert d
        return self*Alg(x.a/d,-x.b/d,self.D)
    def __rtruediv__(self,x):return self.cv(x)/self
    def __pow__(self,n):
        assert n>=0
        r=self.cv(1);a=self
        while n:
            if n&1:r=r*a
            n//=2;a=a*a
        return r
    def __bool__(self):return bool(self.a or self.b)
    def __eq__(self,x):
        x=self.cv(x);return self.a==x.a and self.b==x.b
    def __repr__(self):return f"({self.a}+{self.b}sqrt{self.D})"

def sum0(xs):return sum(xs,0)
def dot(a,b):return sum0(x*y for x,y in zip(a,b))
def trans(A):return [list(v) for v in zip(*A)]
def matvec(A,x):return [dot(r,x) for r in A]

@lru_cache(None)
def sqrt_iv(D):
    k=g.isqrt(g.mpz(D)<<(2*REF_BITS))
    return Q(k,2**REF_BITS),Q(k+1,2**REF_BITS)

def iv_add(x,y):return x[0]+y[0],x[1]+y[1]
def iv_neg(x):return -x[1],-x[0]
def iv_sub(x,y):return iv_add(x,iv_neg(y))
def iv_scale(a,x):
    u,v=a*x[0],a*x[1]
    return min(u,v),max(u,v)
def iv_square(x):
    a,b=x
    return (ZERO if a<=0<=b else min(a*a,b*b),max(a*a,b*b))
def iv_sum(xs):
    r=(ZERO,ZERO)
    for x in xs:r=iv_add(r,x)
    return r
def iv_alg(x):
    if isinstance(x,Alg):return iv_add((x.a,x.a),iv_scale(x.b,sqrt_iv(x.D)))
    x=Q(x);return x,x
def iv_n2(xs):return iv_sum(iv_square(x) for x in xs)
def exact_n2(xs):return sum0(x*x for x in xs)

def rn(x):
    if isinstance(x,Alg):
        a,b=iv_alg(x); aa,bb=g.mpfr(a),g.mpfr(b)
        assert aa==bb,(x,g.get_context().precision)
        return aa
    return g.mpfr(x)

def directed(fun,x):
    lohi=[]
    for mode in (g.RoundDown,g.RoundUp):
        with g.context(precision=REF_BITS,round=mode):
            v=g.mpfr(x)
            assert Q(v)==x
            lohi.append(Q(fun(v)))
    return tuple(lohi)

@lru_cache(None)
def exp_negative(a):
    assert a>=0
    if a>=REF_BITS:
        # e>2; this is conservative even for extreme stiffness.
        return ZERO,Q(1,2**REF_BITS)
    return directed(g.exp,-a)

@lru_cache(None)
def sincos(a):
    return directed(g.sin,a),directed(g.cos,a)

def solve(A,b,native=False):
    """One RHS. Exact paths use first nonzero pivot, native uses abs pivoting."""
    X=[list(r)+[v] for r,v in zip(A,b)];n=len(b)
    for j in range(n):
        if native:
            k=max(range(j,n),key=lambda i:abs(X[i][j]))
        else:
            k=next((i for i in range(j,n) if X[i][j]),j)
        if not X[k][j]:raise ArithmeticError("singular pivot")
        X[j],X[k]=X[k],X[j]
        for i in range(j+1,n):
            if not X[i][j]:continue
            a=X[i][j]/X[j][j]; X[i][j]=0
            for l in range(j+1,n+1):
                X[i][l]=X[i][l]-a*X[j][l]
    y=[0]*n
    for i in reversed(range(n)):
        y[i]=(X[i][-1]-dot(X[i][i+1:n],y[i+1:n]))/X[i][i]
    return y

def det_exact(A):
    A=[row[:] for row in A];n=len(A);d=ONE
    for j in range(n):
        k=next((i for i in range(j,n) if A[i][j]),j)
        if not A[k][j]:return ZERO
        if k!=j:A[j],A[k]=A[k],A[j];d=-d
        t=A[j][j];d*=t
        for i in range(j+1,n):
            a=A[i][j]/t
            for l in range(j+1,n):A[i][l]-=a*A[j][l]
    return d

def accretive(A,b):
    n=len(b)
    S=[[b[i]*A[i][j]+b[j]*A[j][i] for j in range(n)] for i in range(n)]
    return all(det_exact([[S[i][j] for j in K] for i in K])>=0
               for k in range(1,n+1) for K in combinations(range(n),k))

def collocation(c):
    s=len(c);polys=[]
    for j in range(s):
        poly=[c[0].cv(1)]
        for k in range(s):
            if k==j:continue
            nxt=[c[0].cv(0)]*(len(poly)+1)
            for l,u in enumerate(poly):
                nxt[l]-=u*c[k]/(c[j]-c[k])
                nxt[l+1]+=u/(c[j]-c[k])
            poly=nxt
        polys.append([u/(l+1) for l,u in enumerate(poly)])
    def F(poly,x):return sum0(u*x**(l+1) for l,u in enumerate(poly))
    A=[[F(poly,t) for poly in polys] for t in c]
    b=[F(poly,c[0].cv(1)) for poly in polys]
    return A,b,c

def mk(A,b,D=2):
    A=[[Alg(x,0,D) if not isinstance(x,Alg) else x for x in r] for r in A]
    b=[Alg(x,0,D) if not isinstance(x,Alg) else x for x in b]
    return A,b,[sum0(r) for r in A]

def methods():
    R=lambda a,b=0:Alg(a,b,6)
    G=lambda a,b=0:Alg(a,b,3)
    gam=Alg(1,-Q(1,2),2)
    return {
        "Euler":(1,*mk([[1]],[1])),
        "midpoint":(2,*mk([[Q(1,2)]],[1])),
        "LobattoIIIC2":(2,*mk([[Q(1,2),-Q(1,2)],[Q(1,2),Q(1,2)]],[Q(1,2)]*2)),
        "SDIRK2":(2,*mk([[gam,0],[1-gam,gam]],[1-gam,gam])),
        "RadauIIA2":(3,*collocation([Alg(Q(1,3)),Alg(1)])),
        "Gauss2":(4,*collocation([G(Q(1,2),-Q(1,6)),G(Q(1,2),Q(1,6))])),
        "RadauIIA3":(5,*collocation([R(Q(2,5),-Q(1,10)),R(Q(2,5),Q(1,10)),R(1)])),
    }

@lru_cache(None)
def trees(n):
    if n==1:return ((),)
    choices=[(k,t) for k in range(1,n) for t in trees(k)]
    out=[]
    def go(rem,j,cs):
        if not rem:out.append(tuple(cs));return
        for i in range(j,len(choices)):
            k,t=choices[i]
            if k>rem:break
            go(rem-k,i,cs+[t])
    go(n-1,0,[])
    return tuple(out)
@lru_cache(None)
def size(t):return 1+sum(size(u) for u in t)
@lru_cache(None)
def fac(t):return size(t)*product_int(fac(u) for u in t)
def product_int(xs):
    r=1
    for x in xs:r*=x
    return r
def phi(A,t):
    if not t:return [1]*len(A)
    v=[1]*len(A)
    for u in t:v=[x*y for x,y in zip(v,matvec(A,phi(A,u)))]
    return v
def verify_methods(ms):
    n=0
    for name,(p,A,b,c) in ms.items():
        assert all(sum0(r)==x for r,x in zip(A,c))
        assert all(iv_alg(x)[0]>0 for x in b)
        for k in range(1,p+1):
            for t in trees(k):
                assert dot(b,phi(A,t))==Q(1,fac(t)),(name,t)
                n+=1
        assert any(dot(b,phi(A,t))!=Q(1,fac(t)) for t in trees(p+1)),name
    return n

# Cases deliberately differ in generator geometry and scale, not counted as
# independent ODE structures. h=1, t0=0. All raw input coefficients exact dyadics.
def cases():
    out=[]
    def add(domain,tag,J,y0,a,**kw):
        a=Q(a)
        scale=max(abs(q) for r in J for q in r)
        band="small" if scale<=Q(1,4) else "stiff" if scale>=256 else "medium"
        out.append(dict(domain=domain,tag=str(tag),J=[[Q(q) for q in r] for r in J],
                        y0=list(map(Q,y0)),a=a,band=band,**kw))
    for a in map(Q,["1/256","1/4","1","4","16","256",2**16,2**32]):
        for y0 in map(Q,["7/8","-11/16","33/64","129/128"]):
            add("relaxation",f"{a}:{y0}",[[-a]],[y0],a)
    for a in map(Q,["1/256","1/2","4","64"]):
        for omega in map(Q,["1/4","1","5/2","6","16","256",2**16]):
            for y0 in [(Q(7,8),Q(-3,4)),(Q(1,64),Q(17,16))]:
                add("damped-rotation",f"{a}:{omega}:{y0}",[[-a,-omega],[omega,-a]],y0,a,omega=omega)
    for a in map(Q,[1,4,256,2**16]):
        for k in (Q(2),8*a):
            for y0 in [(Q(7,8),Q(1,8)),(Q(-1,4),Q(17,16))]:
                add("nonnormal",f"{a}:{k}:{y0}",[[-a,k],[0,-1]],y0,a,coupling=k)
    # g(t)=3/4 - t/2 + (3/8)t^2 + t^3/4.
    for a in map(Q,["1/256","1/2","4","256",2**16,2**32]):
        for y0 in (Q(3,4),Q(7,8)):
            add("forced-relaxation",f"{a}:{y0}",[[-a]],[y0],a)
    for a in map(Q,[1,256,2**16]):
        for y0 in [(Q(1,2**12),Q(2**12)),(Q(2**12),Q(1,2**12))]:
            add("mixed-scales",f"{a}:{y0}",[[-1,0],[0,-a]],y0,a)
    return out

def poly(t):
    # Explicit identical Horner expression on each scalar arithmetic.
    # t has algebraic/rational/MPFR type, and all constants are exact dyadic.
    return Q(3,4)+t*(-Q(1,2)+t*(Q(3,8)+t*Q(1,4)))
def dpoly(t):return -Q(1,2)+t*(Q(3,4)+t*Q(3,4))

def force(C,t):
    if C["domain"]=="forced-relaxation":
        return [C["a"]*poly(t)+dpoly(t)]
    return [t*0]*len(C["y0"])

def rhs(C,t,Y,native=False):
    if C["domain"]=="forced-relaxation":
        # Evaluate stable difference rather than the separately expanded
        # forcing used to assemble the linear stage-value equations.
        return [-C["a"]*(Y[0]-poly(t))+dpoly(t)]
    return matvec(C["J"],Y)

def flow(C):
    y=C["y0"];a=C["a"];dom=C["domain"];e=exp_negative(a)
    if dom=="relaxation":return [iv_scale(y[0],e)]
    if dom=="forced-relaxation":
        v=Q(poly(ONE));return [iv_add((v,v),iv_scale(y[0]-Q(3,4),e))]
    if dom=="mixed-scales":return [iv_scale(y[0],exp_negative(ONE)),iv_scale(y[1],e)]
    if dom=="damped-rotation":
        s,c=sincos(C["omega"])
        def iv_mul(a,b):
            v=[x*y for x,y in product(a,b)]
            return min(v),max(v)
        return [iv_mul(e,iv_add(iv_scale(y[0],c),iv_scale(-y[1],s))),
                iv_mul(e,iv_add(iv_scale(y[0],s),iv_scale(y[1],c)))]
    assert dom=="nonnormal"
    k=C["coupling"];e1=exp_negative(ONE)
    x=iv_scale(y[0]+k*y[1],e1) if a==1 else iv_add(iv_scale(y[0],e),iv_scale(k*y[1]/(a-1),iv_sub(e1,e)))
    return [x,iv_scale(y[1],e1)]

def assemble(A,c,C,native):
    s=len(A);d=len(C["y0"])
    F=[force(C,t) for t in c]
    M=[[int(i==j and k==l)-A[i][j]*C["J"][k][l]
        for j in range(s) for l in range(d)]
       for i in range(s) for k in range(d)]
    rhs=[C["y0"][k]+sum0(A[i][j]*F[j][k] for j in range(s)) for i in range(s) for k in range(d)]
    if native:
        M=[[g.mpfr(x) for x in row] for row in M]
        rhs=list(map(g.mpfr,rhs))
    return M,rhs

def output(b,F,y):
    return [v+sum0(bi*fi[k] for bi,fi in zip(b,F)) for k,v in enumerate(y)]
def blocks(Y,d):return [Y[i:i+d] for i in range(0,len(Y),d)]
def exact_step(A,b,c,C):
    M,r=assemble(A,c,C,False);Y=solve(M,r)
    assert matvec(M,Y)==r
    d=len(C["y0"]);F=[rhs(C,ci,yi) for ci,yi in zip(c,blocks(Y,d))]
    return M,r,Y,output(b,F,C["y0"])

def coeff_native(C):
    D=dict(C)
    D["a"]=rn(C["a"])
    D["J"]=[[rn(x) for x in r] for r in C["J"]]
    D["y0"]=[rn(x) for x in C["y0"]]
    assert Q(D["a"])==C["a"]
    assert [[Q(x) for x in r] for r in D["J"]]==C["J"] and list(map(Q,D["y0"]))==C["y0"]
    return D

def matmul(A,B):return [[dot(r,c) for c in trans(B)] for r in A]

def transfer(M,b,C,mu):
    s=len(b);d=len(C["y0"]);Mt=trans(M)
    Cb=[[b[j]*C["J"][k][l] for j in range(s) for l in range(d)] for k in range(d)]
    rows=[solve(Mt,r) for r in Cb]
    return [[a+mu[j]*int(k==l) for (j,l),a in zip(product(range(s),range(d)),r)]
            for k,r in enumerate(rows)]

def cov(rows,b,d):
    s=len(b)
    return [[sum0(u[j*d+k]*v[j*d+k]/b[j] for j in range(s) for k in range(d))
             for v in rows] for u in rows]

def sqnorm_iv_diff(y,ref):return iv_n2(iv_sub(iv_alg(x),r) for x,r in zip(y,ref))
def cmp(a,b):
    return "better" if a<b else "worse" if a>b else "tie"
def cmp_iv(a,b,same=False):
    if same:return "tie"
    if a[1]<b[0]:return "better"
    if b[1]<a[0]:return "worse"
    return "unresolved"

def median(a):
    a=sorted(a);n=len(a)
    return (a[(n-1)//2]+a[n//2])/2 if n else None

def num_sqrt(x):
    with g.context(precision=64):
        return float(g.sqrt(g.mpfr(x)))

def main():
    ms=methods();npaid=verify_methods(ms);cc=cases()
    assert len({(c["domain"],c["tag"]) for c in cc})==len(cc)
    count=Counter();checks=Counter();failures=[]
    compare=defaultdict(Counter);ratios=defaultdict(list);magnitude=defaultdict(list)
    largest=defaultdict(Counter);worst={}
    # All exact intended maps and oracle enclosures cached once.
    intended={}
    for name,(p,A,b,c) in ms.items():
        for C in cc:
            key=(name,C["domain"],C["tag"])
            intended[key]=exact_step(A,b,c,C)[-1]
    refs={(C["domain"],C["tag"]):flow(C) for C in cc}
    for name,(p,A,b,c) in ms.items():
        for q in FORMATS:
            with g.context(precision=q,round=g.RoundToNearest):
                An=[[rn(x) for x in r] for r in A]
                bn=[rn(x) for x in b];cn=[rn(x) for x in c]
            Aq=[[Q(x) for x in r] for r in An];bq=list(map(Q,bn));cq=list(map(Q,cn))
            assert all(v>0 for v in bq)
            ell=solve(trans(Aq),bq);assert matvec(trans(Aq),ell)==bq
            ac=accretive(Aq,bq)
            checks["accretive-formats"]+=ac
            stiff=ell==[ZERO]*(len(b)-1)+[ONE]
            for C in cc:
                key=(C["domain"],C["tag"]);dom=C["domain"];band=C["band"]
                label=(name,q,*key)
                d=len(C["y0"]);s=len(b);count["attempted"]+=1
                ivref=refs[key];exactint=intended[(name,*key)]
                try:
                    M,v,Y,ystored=exact_step(Aq,bq,cq,C)
                    with g.context(precision=q,round=g.RoundToNearest):
                        Cn=coeff_native(C)
                        Mn,vn=assemble(An,cn,Cn,True)
                        Ynative=solve(Mn,vn,True)
                        Fnative=[rhs(Cn,t,yi,True) for t,yi in zip(cn,blocks(Ynative,d))]
                        by=output(bn,Fnative,Cn["y0"])
                        elln=[rn(m) for m in ell];ell0=rn(ONE-sum0(ell))
                        sy=Ynative[-d:] if stiff else [
                            ell0*Cn["y0"][k]+sum0(elln[i]*Ynative[i*d+k] for i in range(s)) for k in range(d)]
                        my=[(v0+v1)/2 for v0,v1 in zip(by,sy)]
                    assert all(g.is_finite(x) for x in Ynative+by+sy+my)
                except ArithmeticError as e:
                    failures.append([*label,str(e)]);continue
                Yhat=list(map(Q,Ynative));F=[rhs(C,t,yi) for t,yi in zip(cq,blocks(Yhat,d))]
                Ydiff=[a-b for a,b in zip(Yhat,Y)]
                r=[a-b for a,b in zip(matvec(M,Yhat),v)]
                r_direct=[Yhat[i*d+k]-C["y0"][k]-sum0(Aq[i][j]*F[j][k] for j in range(s))
                          for i in range(s) for k in range(d)]
                assert r==r_direct==matvec(M,Ydiff);checks["exact-residual"]+=1
                ybm=output(bq,F,C["y0"])
                ysm=[(ONE-sum0(ell))*C["y0"][k]+sum0(ell[i]*Yhat[i*d+k] for i in range(s)) for k in range(d)]
                assert [x-y for x,y in zip(ysm,ybm)]==[sum0(ell[i]*r[i*d+k] for i in range(s)) for k in range(d)]
                checks["stage-reconstruction"]+=1
                choices={
                    "weighted":([ZERO]*s,by),
                    "stage":(ell,sy),
                    "midpoint":([v/2 for v in ell],my)}
                if name=="RadauIIA2":
                    mu=[Q(3,4),Q(1,2)]
                    hcoef=ONE-sum0(mu)
                    kcoef=[bq[j]-sum0(mu[i]*Aq[i][j] for i in range(s)) for j in range(s)]
                    # One-time conversion of exact affine coefficients of the
                    # correction for this *stored* tableau.
                    with g.context(precision=q,round=g.RoundToNearest):
                        h0=rn(hcoef);mn=[rn(x) for x in mu];kn=[rn(x) for x in kcoef]
                        ay=[h0*Cn["y0"][k]+sum0(mn[i]*Ynative[i*d+k] for i in range(s))
                            +sum0(kn[i]*Fnative[i][k] for i in range(s)) for k in range(d)]
                        # Explicit recomputed-residual implementation control.
                        rr=[Ynative[i*d+k]-Cn["y0"][k]-sum0(An[i][j]*Fnative[j][k] for j in range(s))
                            for i in range(s) for k in range(d)]
                        ry=[by[k]+sum0(mn[i]*rr[i*d+k] for i in range(s)) for k in range(d)]
                    choices["lhp-affine"]=(mu,ay);choices["lhp-residual"]=(mu,ry)
                r2=sum0(bq[i]*r[i*d+k]**2 for i in range(s) for k in range(d))
                ell2=sum0(x*x/v for x,v in zip(ell,bq))
                E={}
                coeffiv=sqnorm_iv_diff(ystored,[iv_alg(v) for v in exactint])
                trunciv=sqnorm_iv_diff(exactint,ivref)
                for mode,(mu,yout) in choices.items():
                    ymath=[ybm[k]+sum0(mu[i]*r[i*d+k] for i in range(s)) for k in range(d)]
                    if mode=="stage":assert ymath==ysm
                    if mode.startswith("lhp"):
                        assert ymath==[hcoef*C["y0"][k]+sum0(mu[i]*Yhat[i*d+k] for i in range(s))
                                       +sum0(kcoef[i]*F[i][k] for i in range(s)) for k in range(d)]
                    yout=list(map(Q,yout))
                    es=[a-b for a,b in zip(ymath,ystored)]
                    eo=[a-b for a,b in zip(yout,ymath)]
                    en=[a-b for a,b in zip(yout,ystored)]
                    assert [a+b for a,b in zip(es,eo)]==en
                    # Exact algebraic coefficient-conversion decomposition.
                    ec=[v-u for v,u in zip(ystored,exactint)]
                    assert [a+b+c for a,b,c in zip(es,eo,ec)]==[v-u for v,u in zip(yout,exactint)]
                    checks["channel-decomposition"]+=1
                    T=transfer(M,bq,C,mu)
                    assert matvec(T,r)==es;checks["exact-transfer"]+=1
                    G=cov(T,bq,d)
                    # For the normal scalar/rotation/diagonal generators the
                    # two real component rows are orthogonal in the weighted
                    # product space. Their max norm is exact operator norm.
                    if dom!="nonnormal":
                        assert all(G[i][j]==0 for i in range(d) for j in range(d) if i!=j)
                        if dom=="damped-rotation":assert G[0][0]==G[1][1]
                        amp=max(G[i][i] for i in range(d))
                        assert exact_n2(es)<=amp*r2
                        checks["exact-normal-bound"]+=1
                        if mode=="midpoint" and dom!="damped-rotation" and ac:
                            assert amp<=ell2/4
                            checks["exact-negative-real-minimax"]+=1
                        if name=="RadauIIA2" and dom=="damped-rotation" and mode.startswith("lhp"):
                            magnitude[(name,mode,"stored-operator")].append(num_sqrt(amp))
                    n2=exact_n2(C["y0"])
                    E[mode]={"solver":exact_n2(es),"output-roundoff":exact_n2(eo),
                             "native":exact_n2(en),"total":sqnorm_iv_diff(yout,ivref),
                             "yout":yout}
                    zz=E[mode]["native"]/n2
                    wkey=(dom,band,mode)
                    if wkey not in worst or zz>worst[wkey][0]:
                        worst[wkey]=(zz,{"method":name,"q":q,"case":C["tag"],
                                         "native":num_sqrt(zz),"solver":num_sqrt(E[mode]["solver"]/n2),
                                         "output-roundoff":num_sqrt(E[mode]["output-roundoff"]/n2)})
                    terms={"solver":(E[mode]["solver"],)*2,
                           "output-roundoff":(E[mode]["output-roundoff"],)*2,
                           "coefficient":coeffiv,"truncation":trunciv}
                    wins=[m for m in terms if all(terms[m][0]>terms[o][1] for o in terms if o!=m)]
                    largest[(mode,"all")][wins[0] if wins else "not-strict"]+=1
                    largest[(mode,dom,band)][wins[0] if wins else "not-strict"]+=1
                    for channel in ("solver","output-roundoff","native"):
                        magnitude[(dom,band,mode,channel)].append(num_sqrt(E[mode][channel]/n2))
                    if r2:magnitude[(dom,band,mode,"observed-amplification")].append(num_sqrt(E[mode]["solver"]/r2))
                # Shared channels are not counted once for each output.
                magnitude[(dom,band,"shared","coefficient")].append(num_sqrt(sum(coeffiv)/(2*n2)))
                magnitude[(dom,band,"shared","truncation")].append(num_sqrt(sum(trunciv)/(2*n2)))
                for mode in E:
                    if mode=="weighted":continue
                    for basemode in ("weighted","stage") if mode!="stage" else ("weighted",):
                        for ch in ("solver","native","total"):
                            if ch=="total":
                                v=cmp_iv(E[mode][ch],E[basemode][ch],E[mode]["yout"]==E[basemode]["yout"])
                            else:
                                v=cmp(E[mode][ch],E[basemode][ch])
                            for group in (("all",), (dom,band), (name,str(q)), (name,dom,band)):
                                key0=(mode,basemode,ch,*group)
                                compare[key0][v]+=1
                                if ch!="total" and E[basemode][ch]:
                                    ratios[key0].append(num_sqrt(E[mode][ch]/E[basemode][ch]))
                count["completed"]+=1
            print("completed",name,q,flush=True)
    summary={
        "cases_by_domain":dict(sorted(Counter(C["domain"] for C in cc).items())),
        "paid_order_conditions":npaid,"counts":dict(count),
        "checks":dict(checks),"failures":failures,
        "comparisons":[{"key":list(k),"counts":dict(sorted(v.items())),
                        "median_ratio_nonzero_base":median(ratios[k])}
                       for k,v in sorted(compare.items())],
        "magnitudes":[{"key":list(k),"median":median(v),"max":max(v),"count":len(v),"zero":v.count(0)}
                      for k,v in sorted(magnitude.items())],
        "largest":[{"key":list(k),"counts":dict(sorted(v.items()))} for k,v in sorted(largest.items())],
        "worst":[{"key":list(k),**v[1]} for k,v in sorted(worst.items())]
    }
    detail=json.dumps(summary,sort_keys=True,separators=(',',':'))
    if "--full" in sys.argv:print("DETAIL_JSON "+detail)
    compact={k:v for k,v in summary.items() if k not in
             ("comparisons","magnitudes","largest","worst")}
    compact["detail_sha256"]=hashlib.sha256(detail.encode()).hexdigest()
    doms=set(summary["cases_by_domain"])
    compact["comparisons"]=[v for v in summary["comparisons"]
        if v["key"][3]=="all" or (
            v["key"][3] in doms and v["key"][2]!="total" and (
                v["key"][0] in ("stage","midpoint") and v["key"][1]=="weighted"
                or v["key"][0].startswith("lhp") and v["key"][3]=="damped-rotation"))]
    compact["magnitudes"]=[v for v in summary["magnitudes"]
        if v["key"][0]=="RadauIIA2" or v["key"][2]=="shared"
           or v["key"][2] in ("weighted","stage") and
              v["key"][3] in ("native","observed-amplification","output-roundoff")]
    compact["largest"]=[v for v in summary["largest"] if v["key"][-1]=="all"]
    compact["worst"]=[v for v in summary["worst"]
                      if v["key"][:2]==["forced-relaxation","stiff"]]
    print("RESULT_JSON "+json.dumps(compact,sort_keys=True,separators=(',',':')))
    print("PASS")

if __name__=="__main__":main()
