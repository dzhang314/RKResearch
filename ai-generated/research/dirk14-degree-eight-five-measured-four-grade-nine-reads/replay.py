from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
from runpy import run_path
from flint import arb
from functools import lru_cache
from math import prod

p=Path(__file__).resolve().parents[1]/"dirk14-degree-eight-five-measured-double-dirty-cubic"/"replay.py"
assert sha256(p.read_bytes()).hexdigest()=="5ef28c0bfa4b41cdc1833ea9182ad471bb5293c718a46b51e7e86d16f88de132"
out=StringIO()
with redirect_stdout(out):
    M=run_path(str(p))
assert out.getvalue()==p.with_name("expected.txt").read_text()
bb,Z,O,nz,check,Q,form,solve,dot,tr,tree,pp,KY=[M[k]for k in (
    "bb","Z","O","nz","check","Q","form","solve","dot","tr","tree","pp","KY",
)]
C0,A0,r6,r7,M0=[M[k]for k in ("C0","A0","r6","r7","M0")]
B7,P,mu,eps,b0,lam,Kh,moment7=[M[k]for k in ("B7","P","mu","eps","b0","lam","Kh","moment7")]
orig=M["base"]
J6=orig["J6"]
S,T=orig["S"],orig["X"]
J5=[bb(a)for a in reversed(S.Poly(S.jacobi(5,1,1,2*T-1),T).monic().all_coeffs())]

class J:
    def __init__(self,v,d=None):
        self.v=v if isinstance(v,arb) else bb(v)
        self.d=[Z,Z,Z] if d is None else d
    @staticmethod
    def get(o):
        return o if isinstance(o,J) else J(o)
    def __add__(self,o):
        o=J.get(o)
        return J(self.v+o.v,[x+y for x,y in zip(self.d,o.d,strict=True)])
    __radd__=__add__
    def __neg__(self):
        return J(-self.v,[-a for a in self.d])
    def __sub__(self,o):
        return self+-J.get(o)
    def __rsub__(self,o):
        return J.get(o)+-self
    def __mul__(self,o):
        o=J.get(o)
        return J(self.v*o.v,[x*o.v+self.v*y for x,y in zip(self.d,o.d,strict=True)])
    __rmul__=__mul__
    def __truediv__(self,o):
        o=J.get(o)
        b=nz(o.v)
        x=self.v/b
        return J(x,[(t-x*u)/b for t,u in zip(self.d,o.d,strict=True)])
    def __rtruediv__(self,o):
        return J.get(o)/self
    def __pow__(self,n):
        if n==0:
            return J(O)
        v=self.v**(n-1)
        return J(v*self.v,[n*v*a for a in self.d])
def poly(c,x):
    r=J(Z)
    for a in reversed(c):
        r=r*x+a
    return r
def jsolve(A,b):
    D=[[J.get(x)for x in L]for L in A]
    B=[J.get(x)for x in b]
    D0=[[x.v for x in L]for L in D]
    v=solve(D0,[x.v for x in B])
    ds=[]
    for j in range(3):
        ds.append(solve(D0,[x.d[j]-dot([a.d[j]for a in L],v)for x,L in zip(B,D,strict=True)]))
    return [J(x,[d[i]for d in ds])for i,x in enumerate(v)]
def mark(x):
    Y=1-lam*x
    return (Y-1)*poly(J6,Y)/Kh
def target(x,k):
    return [x**(j+1)/(j+1)+(k*eps if j==6 else Z)for j in range(7)]+[k*f for f in moment7]
def jd(a,b):
    return sum((J.get(x)*J.get(y)for x,y in zip(a,b,strict=True)),start=J(Z))
def evalg(point):
    f,r,u=[J(x,[O if j==i else Z for j in range(3)])for i,x in enumerate(point)]
    mf=poly(P,f)*mu
    C1=[J(x)for x in C0]+[f,r,u]
    old7=[L+[mf*f**j]for j,L in enumerate(r7[:4])]+[L+[Z]for L in r7[4:]]
    T12=[([a**j for a in C1[:12]]+[Z])for j in range(7)]
    T12+=[L+[Z,(O if i==4 else f if i==5 else Z)]for i,L in enumerate(old7)]
    k_r=mark(r)
    coeff=jsolve(T12,target(r,k_r))
    q=coeff[10];delta=coeff[12]/q
    row12=coeff[:12]
    f7=[mf,mf*f,mf*f*f,mf*f**3,delta,f*delta]
    r7next=[L+[a,Z,Z]for L,a in zip(r7,f7,strict=True)]
    k_u=mark(u)
    T13=[[a**j for a in C1]for j in range(7)]+r7next
    row13=jsolve(T13,target(u,k_u))
    measured=[7,9,11,12]
    QX=[1-lam*C1[i]for i in measured]
    three=[[(X-1)*poly(J6,X),(X-1)*poly(J5,X),X*(X-1)*poly(J6,X)]for X in QX]
    ell=jsolve(tr(three[:3]),three[3])+[J(-O)]
    rows=[A0[7],A0[9],row12,row13]
    r7p=[jd(L,[a**7 for a in C1[:len(L)]])-C1[i]**8/8 for i,L in zip(measured,rows,strict=True)]
    cd=[a*b for a,b in zip(C1,r7next[3],strict=True)]
    c2U=[a*a*b for a,b in zip(C1,r7next[4],strict=True)]
    g1=[jd(L,cd[:len(L)])for L in rows]
    g2=[jd(L,c2U[:len(L)])for L in rows]
    G=[jd(ell,L)for L in (g1,g2,r7p)]
    return G,dict(locals())
def mat(A,B):
    return [[dot(L,R)for R in tr(B)]for L in A]
def mid(x):
    return Q(x.mid().str(105,radius=False))
# Exact center and radius. Only the interval map below establishes existence.
center=list(map(Q,[
    "1.04638320057113612418377391054940526154541890198545614994063452438",
    "0.225408454519003786899457156320016291676489359995665831127832350978",
    "1.31057626625403101381867158068572955961045610976659387294824052610",
]))
R=bb("1e-55")
Y,_=evalg([bb(a)for a in center])
box=[bb(a)+arb(0,R.upper())for a in center]
Gb,data=evalg(box)
C=tr([solve([g.d for g in Y],[O if i==j else Z for i in range(3)])for j in range(3)])
C=[[bb(mid(u))for u in L]for L in C]
D=mat(C,[g.d for g in Gb])
dist=[sum((abs((O if i==j else Z)-a).upper()for j,a in enumerate(L)),start=Z)
      for i,L in enumerate(D)]
assert all(a<bb("0.25")for a in dist)
assert all(abs(dot(L,[g.v for g in Y])).upper()<R/2 for L in C)
assert all(0 in g.v for g in Gb)
C1=[a.v for a in data["C1"]]
f,delta,mf=(data[k].v for k in ("f","delta","mf"))
f7=[a.v for a in data["f7"]]
q=data["q"].v
assert bb(".4295")<q<bb(".4296") and bb(".0893")<delta<bb(".0895")
assert all(abs(f-a).lower()>bb(".017")for a in C0+C1[11:])
measure=[0,7,9,11,12]
for k,i in enumerate(measure):
    for j in measure[k+1:]:
        assert abs(C1[i]-C1[j]).lower()>bb(".22")
for i in measure[1:]:
    X=1-lam*C1[i]
    assert 0<X<1 and abs(KY(X)/Kh).lower()>bb(".36")
print("Exact three-variable old-grade-nine contraction, all literal tap and proper-clock guards live.")

def ck(x):
    assert 0 in x and abs(x).upper()<bb("1e-18"),x

theta=[Z]+solve([L[1:7]for L in B7],f7)+[Z]
for L,a in zip(B7,f7,strict=True):
    ck(dot(theta,L)-a)
ck(dot(theta,[a*a for a in r6[0][:8]])-mf*mf)
P5=[f**j for j in range(6)]+[mf,f*mf,f*f*mf,delta]
primitive=[]
for j in range(6):
    p0=M0[j]
    dm=[dot(L,p0)-C0[i]**(j+1)/(j+1)for i,L in enumerate(A0[:8])]
    primitive.append(f**(j+1)/(j+1)+dot(theta,dm))
for v in r6:
    primitive.append(dot(theta,[dot(L,v)for L in A0[:8]]))
base11=solve(M0,primitive)+[Z]
slope11=solve(M0,[-a for a in P5])+[O]
A=A0+[base11]+[[a.v for a in data[k]]for k in ("row12","row13")]
ee=[a.v for a in data["ell"]]
idx=data["measured"]
s6=[a**6 for a in C1]
rho=lambda j:[dot(L,[a**j for a in C1])-C1[i]**(j+1)/(j+1)for i,L in enumerate(A)]
unpaid=dot(ee,[dot(A[i],rho(6))for i in idx])
Lambda11=dot(ee,[A[i][10] if i>=10 else Z for i in idx])
assert bb("0.354")<Lambda11<bb("0.355")
slope=Lambda11*dot(slope11,s6)
assert bb("1.3808e-5")<slope<bb("1.3810e-5")
self11=-unpaid/nz(slope)
assert bb("-92.83")<self11<bb("-92.81")
A[10]=[a+self11*b for a,b in zip(base11,slope11,strict=True)]
print("The original fourth read pays at the true eleventh self; the actual affine slope is strictly live.")

for i,L in enumerate(A):
    assert len(L)==i+1
    ck(sum(L,start=Z)-C1[i])
for ii,k in ((11,data["k_r"].v),(12,data["k_u"].v)):
    for j in range(7):
        ck(dot(A[ii],[x**j for x in C1])-C1[ii]**(j+1)/(j+1)-(eps*k if j==6 else Z))
    for v,y in zip(data["r7next"],moment7,strict=True):
        ck(dot(A[ii],[J.get(x).v for x in v])-k*y)
asF6=[L+[z,Z,Z]for L,z in zip(r6,[mf,f*mf,f*f*mf,delta],strict=True)]
asF7=[[J.get(x).v for x in L]for L in data["r7next"]]
CubicD=asF7[3]
M8=tr([[a**j for a in C1]for j in range(9)]+asF6)
assert form(M8,k=13)[0]==13
dec=lambda v:solve(M8,v)[:9]
Pold=[dec([a**j*b for a,b in zip(C1,CubicD,strict=True)])for j in range(3)]+[dec(asF7[5])]
for p in Pold:
    for i in measure:
        ck(pp(p,C1[i]))
assert form([P[5:]for P in Pold],k=4)[0]==4
rho6=rho(6)
d1=[x*y for x,y in zip(C1,CubicD,strict=True)]
d2=[x*x*y for x,y in zip(C1,asF7[4],strict=True)]
paid=asF7+[d2,rho6]
assert form(tr(paid),k=8)[0]==8
Ad=[dot(L,CubicD)for L in A]
FA=dot(ee,[dot(A[i],Ad)for i in idx])
assert bb("-.00056365")<FA<bb("-.00056364")
assert form(tr(paid+[Ad]),k=9)[0]==9
assert all(abs(rho6[i]).lower()>bb(".00005")for i in idx)
# Recompute the four actual original grade-nine reads on the final literal A.
for v in (d1,d2,rho6):
    ck(dot(ee,[dot(A[i],v)for i in idx]))
ck(dot(ee,[rho(7)[i]for i in idx]))

@lru_cache(None)
def phi(T):
    if not T:
        return [O]*13
    return [prod(P,start=O)for P in zip(*([dot(L,phi(v))for L in A]for v in T),strict=True)]
n8=count=0
for n in range(1,9):
    for T in tree["trees"](n):
        vals=phi(T)
        v=[a-bb(Q(n,tree["den"](T)))*x**(n-1)for a,x in zip(vals,C1,strict=True)]
        count+=1
        if n<=7:
            for i in measure:
                ck(v[i])
        if n<=6:
            ck(v[10]-dot(theta,v[:8]))
        if n==8:
            n8+=1
            for i in measure:
                ck(Kh*v[i]-KY(O-lam*C1[i])*v[7])
assert (count,n8)==(200,115)
bad=((((),(),(),((),())),),)
tree_size=lambda X:1+sum(tree_size(a)for a in X)
assert tree_size(bad)==9
vals=phi(bad)
bad_v=[a-bb(Q(9,tree["den"](bad)))*x**8 for a,x in zip(vals,C1,strict=True)]
res=dot(ee,[bad_v[i]for i in idx])
ck(res-FA)
assert bb("-.00056365")<res<bb("-.00056364")
print("All 200 actual old profiles and the exact four grade-nine reads pass; the independent actual A(Ad) read strictly fails.")
print("The paid profile span has rank eight, while actual Ad restores rank nine; no full grade-nine claim.")
