"""Quadratic genuine second-clock elimination after the zero-diagonal K2/K3 theorem."""
from fractions import Fraction
from flint import nmod_poly, fmpq_poly, fmpq
import sympy as S
import argparse
from hashlib import sha256
from pathlib import Path
from runpy import run_path
A=argparse.ArgumentParser()
A.add_argument('--prime',type=int,help='formal residue-field diagnostic; exact by default')
A.add_argument('--exact',action='store_true')
A.add_argument('--output',type=Path)
A.add_argument('--sample',type=int)
args=A.parse_args()
if args.prime is None:args.exact=True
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
        def gen():
            if n==1:return E.c(-conf[0])
            return E([base(0),base(1)]+[base(0)]*(n-2))
        def __add__(self,t):return E([a+b for a,b in zip(self.v,E.c(t).v)])
        __radd__=__add__
        def __neg__(self):return E([-a for a in self.v])
        def __sub__(self,t):return self+-E.c(t)
        def __rsub__(self,t):return E.c(t)+-self
        def __mul__(self,t):
            w=E.c(t).v
            if not any(v!=0 for v in w[1:]):return E([a*w[0] for a in self.v])
            if not any(v!=0 for v in self.v[1:]):return E([self.v[0]*a for a in w])
            arr=[base(0)]*(2*n-1)
            for i,a in enumerate(self.v):
                if a==0:continue
                for j,b in enumerate(w):
                    if b!=0:arr[i+j]+=a*b
            for i in range(2*n-2,n-1,-1):
                if arr[i]!=0:
                    for j in range(n):
                        if conf[j]!=0:arr[i-n+j]-=arr[i]*conf[j]
            return E(arr[:n])
        __rmul__=__mul__
        def __pow__(self,k):
            aa=E.c(1);bb=self
            while k:
                if k%2:aa*=bb
                k//=2
                if k:bb*=bb
            return aa
        def __eq__(self,b):return self.v==E.c(b).v
        def norm(self):
            M=list(zip(*[(self*E.gen()**j).v for j in range(n)]))
            return det(M)
        def inv(self):
            if n==1:return E.c(self.v[0].inv())
            M=list(zip(*[(self*E.gen()**j).v for j in range(n)]))
            cof=[(-1)**j*det([[v for k,v in enumerate(row) if k!=j] for row in M[1:]]) for j in range(n)]
            d=sum(a*b for a,b in zip(cof,M[0])).inv()
            u=E([c*d for c in cof]);assert self*u==1
            return u
        def __truediv__(self,b):return self*E.c(b).inv()
        def __rtruediv__(self,b):return E.c(b)*self.inv()
    return E

import time
start=time.monotonic()
def tick(s):
    print(round(time.monotonic()-start,3),s,flush=True)
X,z=S.symbols('X z')
J4=lambda s:42*s**4-84*s**3+56*s*s-14*s+1
J5=lambda s:(2*s-1)*(66*s**4-132*s**3+84*s*s-18*s+1)
Hp,Rh=S.div(J5(z*X)*J4(z)-J4(z*X)*J5(z),X-1,X); assert Rh==0
Hp=S.Poly(Hp,X); assert S.expand(Hp.LC()-132*z**5*J4(z))==0
prime=args.prime
def pol(co):
    if args.exact:return fmpq_poly([fmpq(int(Fraction(c).numerator),int(Fraction(c).denominator)) for c in co])
    return nmod_poly([int(Fraction(c).numerator)*pow(int(Fraction(c).denominator),-1,prime)%prime for c in co],prime)
# The only variable denominator is 132 z^5 J4(z). Normalize
# z and J4 separately; otherwise thousands of exact removable factors
# are carried into every coefficient of the outer a-norm.
from functools import lru_cache
ZX=pol([0,1])
JAC=pol([1,-14,56,-84,42])
DEN=132*ZX**5*JAC
if args.exact:
    assert len(JAC.factor()[1])==1 and JAC.factor()[1][0][1]==1
@lru_cache(maxsize=64)
def zp(k):
    return ZX**k
@lru_cache(maxsize=64)
def jp(k):
    return JAC**k
@lru_cache(maxsize=64)
def den(k,j):
    return zp(k)*jp(j) if k and j else (zp(k) if k else jp(j))
def scalar_inverse(v):
    return 1/v if args.exact else pow(int(v),-1,prime)

class Base:
    __slots__=('n','k','j')
    def __init__(self,t):
        if isinstance(t,Base):self.n=t.n;self.k=t.k;self.j=t.j
        elif isinstance(t,(nmod_poly,fmpq_poly)):self.n=t;self.k=0;self.j=0
        else:self.n=pol([t]);self.k=0;self.j=0
    @classmethod
    def raw(cls,n,k,j,simplify=True):
        if not n:k=j=0
        elif simplify:
            if k and n[0]==0:
                a=1
                while a<k and n[a]==0:a+=1
                n//=zp(a);k-=a
            if j and n.degree()>=4 and n%JAC==0:
                p=n.gcd(jp(j))
                h=p.degree()//4
                if not args.exact:
                    while h and p%jp(h)!=0:h-=1
                if h:
                    n//=jp(h);j-=h
        u=object.__new__(cls);u.n=n;u.k=k;u.j=j
        return u
    def __add__(self,t):
        b=Base(t);a=self
        if not a.n:return b
        if not b.n:return a
        k=max(a.k,b.k);j=max(a.j,b.j)
        na=a.n if a.k==k and a.j==j else a.n*den(k-a.k,j-a.j)
        nb=b.n if b.k==k and b.j==j else b.n*den(k-b.k,j-b.j)
        return Base.raw(na+nb,k,j)
    __radd__=__add__
    def __neg__(self):return Base.raw(-self.n,self.k,self.j,False)
    def __sub__(self,t):return self+-Base(t)
    def __rsub__(self,t):return Base(t)+-self
    def __mul__(self,t):
        a=self;b=Base(t)
        return Base.raw(a.n*b.n,a.k+b.k,a.j+b.j,not args.exact)
    __rmul__=__mul__
    def __pow__(self,k):
        return Base.raw(self.n**k,self.k*k,self.j*k,not args.exact)
    def __eq__(self,t):
        b=Base(t);a=self
        if a.k==b.k and a.j==b.j:return a.n==b.n
        if not a.n or not b.n:return a.n==b.n
        # Exact normalized polynomials with different prime denominator
        # powers cannot agree. In finite fields retain a direct test.
        if args.exact:return False
        k=max(a.k,b.k);j=max(a.j,b.j)
        return a.n*den(k-a.k,j-a.j)==b.n*den(k-b.k,j-b.j)
    def inv(self):
        if self.n.degree()==0 and self.n:
            return Base.raw(den(self.k,self.j)*scalar_inverse(self.n[0]),0,0)
        assert self.n==DEN and self.k==0 and self.j==0
        return Base.raw(pol([Fraction(1,132)]),5,1)
    def __truediv__(self,t):return self*Base(t).inv()
    def __rtruediv__(self,t):return Base(t)*self.inv()

def ev(co,t,k):
    a=k(co[-1])
    for c in reversed(co[:-1]):a=a*t+k(c)
    return a
def cp(F,k,var,vals):
    pp=S.Poly(F,*var,domain=S.QQ)
    # Cache powers per input, preserving exactly the same polynomial.
    powers=[[v**i for i in range(pp.degree(x)+1)] for x,v in zip(var,vals)] if not pp.is_zero else []
    out=k(0)
    for deg,co in pp.terms():
        if co==0:continue
        e=k(co)
        for j,i in enumerate(deg):
            if i:e*=powers[j][i]
        out+=e
    return out
def dims(x):
    if isinstance(x,Base):return (x.n.degree(),x.k+4*x.j)
    return tuple(max(v) for v in zip(*(dims(t) for t in x.v)))
def norm(e,depth):
    for _ in range(depth):e=e.norm()
    return e
def matadj(A):
    n=len(A)
    return [[(-1)**(i+j)*det([[v for l,v in enumerate(row) if l!=i] for k,row in enumerate(A) if k!=j]) for j in range(n)] for i in range(n)]
def dot(L,w):
    return sum(e*f for e,f in zip(L,w))
Z=Base(pol([0,1] if args.sample is None else [args.sample]))
hc=[cp(Hp.nth(i),Base,[z],[Z]) for i in range(5)]
hc=[h/hc[-1] for h in hc]
Ord=Ext(hc[:4],Base); E=Ord.c; a=Ord.gen()
s2=E(hc[3])+a; s1=E(hc[2])+a*s2; s0=E(hc[1])+a*s1
assert E(hc[0])==-a*s0
Sh=[s0,s1,s2,E(1)]
tick(('ordinary hull',dims(a),dims(s0)))

def ts(t0,t1,t2,k):
    return [-k(t0),k(t0)-k(t1),k(t1)-k(t2),k(t2)-1]
def rprim(X,k):
    return X**5/5+k(s2)*X**4/4+k(s1)*X**3/3+k(s0)*X*X/2
def jprim(X,k):
    return X**6/6+k(s2)*X**5/5+k(s1)*X**4/4+k(s0)*X**3/3
def hpv(X,k,Z):
    t=k(Z)*X
    return X*(42*t**4-84*t**3+56*t*t-14*t+1)

P=Ext([-9*s0,(6*s1-9*s0)/2,(s1-3*s2-s0)/2],E); F=P.c; p=P.gen()
L=p*p*(F(s2)-p)-(p+6)*F(s0)
Hb=12*L
ell=3*L-p**3
mu=p*(p+6)*F(s0)
b=ell-mu
D=p+6
ds=10*(2*p+3)
bm=-mu;bl=ell
cm=-2*p*bm
cl=(8*p+6)*bm-2*p*bl+p*Hb
cq=(8*p+6)*bl-p*Hb
c0=cm*(bm-Hb)+ds*bm*bm
c1=cm*(bl+Hb)+cl*(bm-Hb)-ds*(bm*bm-2*bm*bl)
c2=cl*(bl+Hb)+cq*(bm-Hb)-ds*(2*bm*bl-bl*bl)
c3=cq*(bl+Hb)-ds*bl*bl
K0coeff=[F(s0),F(s1),F(s2),F(1)]

# Common power matrix. Use complementary 2x2 minors to deflate
# the common adjugate determinant from every paid two-sample wedge.
TA=Ext(ts(s0,s1,s2,F),F); C=TA.c; u=TA.gen()
sp=ev(K0coeff,u,C)
pi=u*(C(D)*u*u+C(p*D)*u+C(p*p))
pg=C(b)*pi+C(D*p**3)*sp
# Multiplication by S has identical columns modulo (X-1)S.
# The pure S×S minor vanishes, so the 2×2 common factor b*
# is deflated coefficientwise without an inverse.
pp=list(zip(*[(pi*u**i).v for i in range(4)]))
hs=sp.v
hc4=hpv(u,C,F(E(Z)))
dd=rprim(u,C)-jprim(u,C)
from itertools import combinations
pairs=list(combinations(range(4),2))
mdef={}
for i,j in pairs:
    j0,j1=[a for a in range(4) if a not in (i,j)]
    v=F(0)
    for k,l in pairs:
        r0,r1=[a for a in range(4) if a not in (k,l)]
        b1=pp[r0][j0]*pp[r1][j1]-pp[r0][j1]*pp[r1][j0]
        b2=(pp[r0][j0]-pp[r0][j1])*hs[r1]+hs[r0]*(pp[r1][j1]-pp[r1][j0])
        v+=(-1)**(i+j+k+l)*(hc4.v[k]*dd.v[l]-hc4.v[l]*dd.v[k])*(b*b1+D*p**3*b2)
    mdef[i,j]=v
if args.sample is not None:
    mm=list(zip(*[(pg*u**k).v for k in range(4)]))
    for i in range(4):
        for j in range(4):
            assert mm[i][j]==b*pp[i][j]+D*p**3*hs[i]
    adj=[(-1)**k*det([[x for j,x in enumerate(row) if j!=k] for row in mm[1:]]) for k in range(4)]
    Adj=TA(adj); DG=dot(adj,mm[0])
    ah=Adj*hc4; ad=Adj*dd
    assert pg*Adj==C(DG)
    assert all(DG*b*mdef[i,j]==ah.v[i]*ad.v[j]-ad.v[i]*ah.v[j] for i,j in pairs)
tick(('all six deflated old-alias complementary minors ready',dims(mdef[2,3])))
# All three coefficients of the genuine cleared L2=d0+d1*Y+d2*Y²
# are affine in the actual first-ghost number r.
bp0,bp1=bm,bl
cp0,cp1,cp2=cm,cl,cq
# r-independent and r-linear parts respectively, using (r-1).
lA=[ds*bm*q-(bm-Hb)*c for q,c in zip([-bm,bm-bl,bl],[cm,cl,cq])]
lB=[ds*bl*q-(bl+Hb)*c for q,c in zip([-bm,bm-bl,bl],[cm,cl,cq])]
L2=[[lA[i],lB[i]] for i in range(3)]
def prod(A,B):
    return [A[0]*B[0],A[0]*B[1]+A[1]*B[0],A[1]*B[1]]
mon=[prod(L2[2],L2[2]),prod(L2[1],L2[2]),prod(L2[1],L2[1]),
     prod(L2[0],L2[2]),prod(L2[0],L2[1]),prod(L2[0],L2[0])]
cs0=[mdef[0,1],-mdef[0,2],mdef[0,3],mdef[1,2]-mdef[0,3],-mdef[1,3],mdef[2,3]]
phi=[sum(x[i]*w for x,w in zip(mon,cs0)) for i in range(3)]
if args.sample is not None:
    rr=F(7)
    qq=[ev(co,rr,F) for co in L2]
    sigma=-qq[1]
    pi0=qq[0]
    W01,W02,W03,W12,W13,W23=[mdef[i,j] for (i,j) in pairs]
    identity=W01*qq[2]**2+W02*sigma*qq[2]+W03*(sigma**2-pi0*qq[2])+W12*pi0*qq[2]+W13*pi0*sigma+W23*pi0**2
    assert ev(phi,rr,F)==identity
tick(('genuine second-clock homogeneous quadratic ready',dims(Ext([F(0)]*3,F)(phi))))
def coeffresultant(left,right,n,m,cast):
    from itertools import permutations
    from collections import Counter
    assert len(left)==n+1 and len(right)==m+1
    M=[[0]*(n+m) for i in range(n+m)]
    for row in range(m):
        for i in range(n+1):M[row][row+n-i]=i+1
    for row in range(n):
        for i in range(m+1):M[row+m][row+m-i]=n+i+2
    ex=Counter()
    for pp in permutations(range(n+m)):
        if not all(M[i][j] for i,j in enumerate(pp)): continue
        h=[0]*(n+m+2)
        for i,j in enumerate(pp):h[M[i][j]-1]+=1
        ex[tuple(h)] += (-1)**sum(pp[i]>pp[j] for i in range(n+m) for j in range(i+1,n+m))
    pp=[[v**i for i in range(1+(m if j<n+1 else n))] for j,v in enumerate(left+list(right))]
    ans=cast(0)
    for powers,co in ex.items():
        if not co:continue
        term=cast(co)
        for j,i in enumerate(powers):
            if i:term*=pp[j][i]
        ans+=term
    return ans
v=coeffresultant([c0,c1,c2,c3],phi,3,2,F)
tick(('relative genuine first/second cubic/quadratic resultant',dims(v)))
sa=norm(v,1)
tick(('inner resultant norm p degrees',dims(sa)))
na=norm(sa,1)
tick(('absolute contact projection process raw degrees',dims(na)))
nd=den(na.k,na.j)
g=na.n.gcd(nd)
num=na.n//g; den=nd//g
tick(('absolute contact projection reduced degrees',(num.degree(),den.degree())))
print('nonzero',bool(num),flush=True)
if args.sample is not None:
    print('sample residue',num,den,flush=True)
    raise SystemExit(0)
from flint import fmpz_poly
def sf(u):return u//u.gcd(u.derivative())
jc0=66*z**4-144*z**3+108*z**2-32*z+3
jc1=66*z**4-120*z**3+72*z**2-16*z+1
wr=(S.diff(J5(z),z)*J4(z)-S.diff(J4(z),z)*J5(z))/2
bf=S.Poly(z*(z-1)*J4(z)*jc0*jc1*wr,z,domain=S.QQ)
bf=pol([bf.nth(i) for i in range(bf.degree()+1)])
phys=sf(num); phys//=phys.gcd(bf)
print('physical squarefree degree',phys.degree(),flush=True)
def layer(tag,pp):
    if args.exact:
        pp=pp.numer()
        pp=pp//pp.content()
        if pp[pp.degree()]<0:pp=-pp
    print(tag,pp.degree(),sorted((h.degree(),m) for h,m in pp.factor()[1]),flush=True)
    c=chr(10).join(map(str,pp.coeffs()))+chr(10)
    print(tag+' coefficients SHA256:',sha256(c.encode()).hexdigest(),flush=True)
    if args.output is not None:
        args.output.mkdir(exist_ok=True,parents=True)
        (args.output/(tag+'.txt')).write_text(c)
layer('physical',phys)
# Low-memory exact recurrence preimages can optionally be checked on selected clock factors.
