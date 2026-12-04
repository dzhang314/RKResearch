"""Five-site weighted base from a three-input early primitive gate."""
from pathlib import Path
import os,json
from fractions import Fraction as fr
from math import factorial,prod
from functools import lru_cache
from flint import arb,fmpq,arb_mat
import sys
path=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(path))
from two_exceptions import v,LOW,HI,mid,ck,A0
P=Path(os.environ.get('RK_RESEARCH_DIR','/tmp/rk-moving/ai-generated/research'))
H=json.loads((P/'erk11-seventeen-double-real'/'head.json').read_text())['B']
def sq(x):return x.sqrt()
def base(wr,Q,diag=False):
    r,w,u,nu=wr
    Z,O=Q(0),Q(1);h=Q(1,3)/w;z=Q(1,3)
    v=O-u
    def ell(k,j):return Q(factorial(k),factorial(k+j+1))
    def weighted(k,j=0):return ell(k,j+2)-6*ell(k,j+3)/v+12*ell(k,j+4)/(v*v)
    def I(f,m=0):return sum((e*weighted(k,m)for k,e in enumerate(f)),Z)
    def nod(xs):
        ans=[O]
        for c in xs:ans=[-c*ans[0]]+[a-c*b for a,b in zip(ans,ans[1:])]+[ans[-1]]
        return ans
    def ev(f,x):
        a=Z
        for v in reversed(f):a=a*x+v
        return a
    def der(f):return [i*a for i,a in enumerate(f)if i]
    L=[Z,Z,5*w/4,-5*(3*w+2)/12,5*(w+3)/16,-O/4]
    P5=[Z,Q(1,42),-Q(1,3),Q(4,3),-Q(2),O,Z]
    P6=[Z,-Q(1,132),Q(5,33),-Q(10,11),Q(25,11),-Q(5,2),O]
    A=ev(P6,u);B=ev(P5,u)
    f=[A*a-B*b for a,b in zip(P5,P6)]
    G=[Z]*6
    for j in range(5,-1,-1):G[j]=f[j+1]+(u*G[j+1]if j<5 else Z)
    gg=ev(L,w)/ev(G,z);G=[a*gg for a in G]
    F=nod([Z,z,r]);f0,f1,f2,f3=[I([Z]*j+F)for j in range(4)]
    den=f1*f1-f0*f2
    S=(-f1*f2+f0*f3)/(-den)
    M=(-f2*f2+f1*f3)/(-den)
    root=(S*S-4*M).sqrt()
    a,b=(S-root)/2,(S+root)/2
    def rr(q):p=fr(q);return Q(p.numerator,p.denominator)
    def coeff(pp):return ev(list(map(rr,pp[0])),w)/ev(list(map(rr,pp[1])),w)
    m=-(w*w-6*w+4)/(w*(w-2))
    P=[[Z]+[coeff(f)for f in row]for row in H]
    P[5]=[a-m*b for a,b in zip(P[5],P[6])]
    P[6]=[(1+m)*x for x in P[6]]
    DP=[der(p)for p in P];DL=der(L)
    A=[[],[Q(2,3)],[Q(1,4),Q(3,4)],[O,-3*O,4*O],[-O,6*O,-4*O,O],
       [w*(4*w*w-13*w+12)/12,-3*w*w*(w-2)/4,w*w*(w-1)/3,-w*w*(w-3)*(w-1)/12,w*w*(w-2)*(w-1)/12],
       [(4*w**3-27*w*w+38*w-12)/12,-3*w*(w*w-6*w+4)/4,w*(w*w-6*w+2)/3,-w*(w-1)*(w*w-6*w+6)/12,w*(w-4)*(w-1)**2/12,O]]
    A[6]=[(x+m*y)/(1+m)for x,y in zip(A[6],A[5]+[Z])]
    A=[[h*x for x in row]for row in A]
    D=[r/h,a/h,b/h];r0=D[0]
    tapr=(h*(ev(L,D[1])-ev(G,a)))/ev(DL,r0)
    tapb=(h*(ev(L,D[2])-ev(G,b))-nu*ev(DL,D[1]))/ev(DL,r0)
    for j,t0 in enumerate(D):
        taps=([],[tapr],[tapb,nu])[j]
        A.append([h*ev(p,t0)-sum((s*ev(q,t)for s,t in zip(taps,D)),Z)for p,q in zip(P,DP)]+taps)
    cs=[Z,z,r,a,b];ids=[0,6,7,8,9]
    B=[Z]*len(A)
    for q,i in enumerate(ids):
        f=nod(cs[:q]+cs[q+1:]);B[i]=I(f)/ev(f,cs[q])
    @lru_cache(None)
    def F(t):
        uu=[U(v) for v in t]
        return [prod((w[i]for w in uu),start=O)for i in range(len(A))]
    @lru_cache(None)
    def U(t):
        b=F(t);return [size(t)*sum((x*y for x,y in zip(row,b)),Z)for row in A]
    @lru_cache(None)
    def size(t):return 1+sum(size(w)for w in t)
    gate=[ev(G,r)-ev(L,r/h)]
    for j in HI[-3:]:
        n,t=vcat[j];w0=U(t)
        gate.append(sum((s*t for s,t in zip(B,w0,strict=True)),Z)/n-weighted(n-1,1))
    return gate,(A,B,cs,G,r,h,nu,weighted,F,DL,DP,L,P)
vcat=v.T
