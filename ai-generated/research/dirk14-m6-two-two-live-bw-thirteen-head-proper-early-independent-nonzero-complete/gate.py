"""Cubic-field leading cancellation and full sextic scale checks."""
from fractions import Fraction as Q
import importlib.util
from os import environ,pathsep
from pathlib import Path
here=Path(__file__).resolve().parent
rr=[Path(p) for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)]
pin=next(r.split("\t")[0] for r in (here/"PINNED.tsv").read_text().splitlines()[1:] if "-early-independent-other-root" in r)
path=next(r/pin/"common.py" for r in rr if (r/pin/"common.py").is_file())
spec=importlib.util.spec_from_file_location("co",path); co=importlib.util.module_from_spec(spec);spec.loader.exec_module(co)
make,pv,add,mul,sc,poly,linterp=co.make,co.pv,co.add,co.mul,co.sc,co.poly,co.linterp

class Cubic:
    """Exact coefficients in Q[x]/(x^3-4x^2+6x-5)."""
    def __init__(self,a):
        if isinstance(a,Cubic):self.a=a.a;return
        cs=list(map(Q,a if isinstance(a,(tuple,list)) else (a,)))
        cs += [Q(0)]*max(0,3-len(cs))
        while len(cs)>3:
            v=cs.pop();k=len(cs)-3
            cs[k]+=5*v;cs[k+1]-=6*v;cs[k+2]+=4*v
        self.a=tuple(cs)
    def __eq__(self,a):return self.a==Cubic(a).a
    def __add__(self,a):return Cubic([u+v for u,v in zip(self.a,Cubic(a).a,strict=True)])
    __radd__=__add__
    def __neg__(self):return Cubic([-u for u in self.a])
    def __sub__(self,a):return self+(-Cubic(a))
    def __rsub__(self,a):return -self+a
    def __mul__(self,a):return Cubic(mul(self.a,Cubic(a).a))
    __rmul__=__mul__
    def __truediv__(self,a):
        aa=Cubic(a).a;assert aa[1:]==(0,0)
        return Cubic([u/aa[0] for u in self.a])
    def __pow__(self,n):
        out=Cubic(1)
        for _ in range(n):out*=self
        return out

def elapsed(K,x):
    """Clear Vieta denominator in exact pinned fifth cubic."""
    _,_,_,W,N=co.profile(K,x)
    A=add(sc(W,N[2]),sc(N,-W[2]))
    B=add(sc(W,N[1]),sc(N,-W[1]))
    V=add(sc(B,-1),[K(0)]+sc(A,-1))
    assert len(A)<=2 and len(V)<=2
    C0=sc([K(0),20610*x*x-34093*x+44065,-17676*x*x+29505*x-38875,3976*x*x-7154*x+9170],K(Q(1,8050)) if K==Cubic else K(1)/8050)
    C1=sc([41220*x*x-68186*x+88130,7844*x*x-13125*x+12775,-20433*x*x+34152*x-41835,5145*x*x-9555*x+10395],K(Q(-1,24150)) if K==Cubic else -K(1)/24150)
    C2=sc([36599*x*x-61040*x+77225,-14823*x*x+26362*x-32885,930*x*x-2910*x+2400],K(Q(1,24150)) if K==Cubic else K(1)/24150)
    C3=sc([-1569*x*x+2536*x-3155,580*x*x-880*x+1085],K(Q(1,4830)) if K==Cubic else K(1)/4830)
    A2,V2=mul(A,A),mul(V,V)
    L=add(add(mul(C0,mul(A2,A)),mul(C1,mul(V,A2))),add(mul(C2,mul(V2,A)),mul(C3,mul(V2,V))))
    return L,A,V,C0,C1,C2,C3

x=Cubic([0,1,0])
L,A,V,C0,C1,C2,C3=elapsed(Cubic,x)
assert len(A)==len(V)==2
if co.mode=="direct":assert C0[3]*A[1]+C1[3]*V[1]==0
assert len(L)==6
assert L[-1]==-4*(1635861*x*x-3110609*x-2837305)/6121521875
print("Characteristic-zero cubic field: cleared Vieta comparison has exact u-degree five, with its degree-six coefficient zero.")

def gcd(K,a,b):
    if co.mode=="fast":
        M=co.fq_default_poly_ctx(K)
        return list(M(a).gcd(M(b)).coeffs())
    while b:a,b=b,co.divfield(a,b,K)[1]
    if a:return sc(a,1/a[-1])
    return a

p=131
assert all(p%i for i in range(2,co.isqrt(p)+1))
co.prove_factors(co.H3,[[(-x)%p,1] for x in co.Xroots],p)
facts={101:[[68,1],[33,54,91,16,1]],24:[[44,1],[33,1],[82,96,124,1]],10:[[93,1],[78,28,1],[93,80,1]]}
lead={101:69,24:126,10:94}
for x0,fs in facts.items():
    K0=make(p,[0,1]); x=K0(x0)
    L=elapsed(K0,x)[0]
    assert len(L)==6 and L[-1]==lead[x0]
    co.prove_factors([int(j) for j in L],fs,p)
    for f in fs:
        K=make(p,f);x,u=K(x0),K.gen()
        LL,A,V,*_=elapsed(K,x)
        assert pv(LL,u,K)==0 and pv(A,u,K)!=0
        v,E=co.early_delta(K,x,u,False)
        assert v==pv(V,u,K)/pv(A,u,K) and E==0
        y,Y,K0,W,N=co.profile(K,x)
        z=[K(1),x,y,u,v]
        B=[K(1),K0*pv(W,u,K)/pv(N,u,K),Y,u*u*pv(W,u,K),v*v*pv(W,v,K)]
        rr=[[c*s**i/a for i,c in enumerate(co.DCO)] for s,a in zip(z,B,strict=True)]
        if co.mode=="fast":
            fits=[linterp(K,z[:3],[rr[i][j] for i in range(3)]) for j in range(7)]
            a,b=[[rr[i][j]-pv(fits[j],z[i],K) for j in range(7)] for i in (3,4)]
        else:
            zz=[z[:3]+[z[m]] for m in (3,4)]
            a,b=([sum(rr[i][j]/pv(poly(K,*(r for l,r in enumerate(s) if l!=k)),z[i],K)
                       for k,i in enumerate([0,1,2,m])) for j in range(7)]
                   for m,s in zip((3,4),zz,strict=True))
        assert a[-1]!=0 and b[-1]!=0 and len(gcd(K,a,b))==1
print("Prime 131: 15 geometric u-places, unit Vieta denominators, and two full coprime sextics for the free scale.")
