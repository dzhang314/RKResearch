"""Exact real DIRK14 reconstruction with a paid eleven-row reverse prefix."""
import itertools
import json
import sys
from functools import cache
from math import prod
from pathlib import Path
from flint import arb as Ball, arb_mat as Mat, arb_poly as Poly, ctx
import sympy as S

HERE=Path(__file__).resolve().parent
RESEARCH=Path(sys.argv[1]).resolve() if len(sys.argv)>1 and not sys.argv[1].startswith("--") else HERE.parent
PREFIX=RESEARCH/"dirk14-paid-high-reverse-eleven"
if not PREFIX.is_dir():
    PREFIX=HERE.parent/"dirk14-paid-high-reverse-eleven"
sys.path.insert(0,str(PREFIX))
import reverse as r

ctx.dps=160
Q=S.Rational
Z=Ball(0)
def b(q):return Ball(str(q))
def nz(v):
    assert 0 not in v, v
    return v
def sign(v):return 1 if v>0 else -1 if v<0 else 0
def esum(xs):return sum(xs,Z)
def dot(a,b):return esum(x*y for x,y in zip(a,b))
def hull(nodes):return Poly.from_roots(nodes)

class D:
    """Value and three rigorous derivative intervals, evaluated recursively."""
    __slots__=("v","d")
    def __init__(self,x,dd=None):
        if isinstance(x,D):
            self.v,self.d=x.v,x.d
        else:
            self.v=Ball(x);self.d=(Z,Z,Z) if dd is None else tuple(dd)
    def __add__(self,r):
        r=D(r)
        return D(self.v+r.v,(a+b for a,b in zip(self.d,r.d)))
    __radd__=__add__
    def __neg__(self):return D(-self.v,(-a for a in self.d))
    def __sub__(self,r):return self+-D(r)
    def __rsub__(self,r):return D(r)+-self
    def __mul__(self,r):
        r=D(r)
        return D(self.v*r.v,(a*r.v+self.v*b for a,b in zip(self.d,r.d)))
    __rmul__=__mul__
    def __truediv__(self,r):
        r=D(r);x=self.v/nz(r.v)
        return D(x,((a-x*b)/r.v for a,b in zip(self.d,r.d)))
    def __rtruediv__(self,r):return D(r)/self
    def __pow__(self,n):
        assert n>=0
        v=D(1)
        for _ in range(n):v=v*self
        return v
    def sqrt(self):
        assert self.v>0
        s=self.v.sqrt()
        return D(s,(a/(2*s) for a in self.d))

PERMS=[
    ((-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4)),p)
    for p in itertools.permutations(range(4))
]
def det(rows):
    return sum((sg*prod((row[k] for row,k in zip(rows,p)),start=D(1))
                for sg,p in PERMS),D(0))

def ae(p,t):
    v=D(0)
    for a in reversed(p):v=v*t+a
    return v
def bpoly(q):return [r.KB(v) for v in q.c]

# Choose the negative root of the exact second high square.
T2=r.ss[0]
ETA2=r.eta(T2)
H2=r.ba(r.p,T2)+ETA2*r.ba(r.M,T2)
Eone=[D(v) for v in r.BE1]
Etwo=[D(v) for v in r.calE(T2,ETA2)]
P0,MG,UI=map(bpoly,(r.p,r.M,r.U))
QL=[bpoly(q) for q,_ in r.qr]
BL=[bpoly(q) for q in r.Bv]
LL=[bpoly(q) for q in r.Lj]
i0=[3,2,4,5,6,7]
oldY=[r.KB(r.y[i]) for i in i0]+[r.KB(r.t),T2]
oldH=[r.KB(r.h[i]) for i in i0]+[r.KB(r.am),H2]
oldH[0]/=2
Z0=S.Symbol("X")
JAC=[]
for j in range(9):
    p=S.Poly(S.jacobi(j,1,1,2*Z0-1),Z0)
    JAC.append([b(p.nth(k)) for k in range(j+1)])

def a_h(t):
    v=[t**j for j in range(4)]
    q=[ae(p,t) for p in QL]
    u=ae(UI,t)
    bb=[ae(p,t)/u for p in BL]
    ll=[ae(p,t)/u for p in LL]
    c0=det([Eone,Etwo,q,bb])
    c1=det([Eone,Etwo,v,bb])+det([Eone,Etwo,q,ll])
    c2=det([Eone,Etwo,v,ll])
    eta=(-c1+(c1*c1-4*c0*c2).sqrt())/(2*c2)
    return ae(P0,t)+eta*ae(MG,t)

def scalar(pts):
    tv,sv,nv=[D(v,(Ball(1) if j==i else Z for j in range(3)))
              for i,v in enumerate(pts)]
    nz(sv.v)
    ys=[*map(D,oldY),tv]
    hh=[*map(D,oldH),a_h(tv)]
    measure=[]
    for i,(v,h) in enumerate(zip(ys,hh)):
        U=ae(UI,v)*(1+nv*v)
        nz(U.v)
        d=prod((v-w for j,w in enumerate(ys) if i!=j),start=D(1))
        measure.append(v*U/(h*d))
    ms=[sum((ell*ae(p,sv*y) for y,ell in zip(ys,measure)),D(0)) for p in JAC]
    return ys,hh,ms

def jacobian(fs):
    return Mat([[u for u in v.d] for v in fs])

def refine():
    u=[b(v) for v in ("1.9693322899721828",".16395277614400677","-.425764319334389")]
    for j in range(12):
        _,_,ms=scalar(u)
        f=ms[5:8]
        vv=Mat([[a.v] for a in f])
        step=jacobian(f).solve(vv)
        nr=max(abs(a.v).upper() for a in f);mr=max(abs(w).upper() for w in step)
        print("Newton",j,"residual",nr.str(14),"step",mr.str(14),flush=True)
        if mr<b("1e-115"):break
        u=[(v-step[i,0]).mid() for i,v in enumerate(u)]
    receipt={"center":[v.mid().str(119,False) for v in u],"radius":"1e-72"}
    (HERE/"root.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(receipt,flush=True)

def common_root():
    x=json.loads((HERE/"root.json").read_text())
    mid=[b(v) for v in x["center"]];rad=b(x["radius"])
    box=[m+Ball(0,rad.upper()) for m in mid]
    _,_,f0=scalar(mid);ys,hh,fb=scalar(box)
    f0,fs=f0[5:8],fb[5:8]
    j0=jacobian(f0)
    nz(j0.det())
    pre=Mat([[j0[i,j].mid() for j in range(3)] for i in range(3)]).inv()
    pre=Mat([[pre[i,j].mid() for j in range(3)] for i in range(3)])
    inz=Mat([[int(i==j) for j in range(3)] for i in range(3)])-pre*jacobian(fs)
    norm=max(sum(abs(inz[i,j]).upper() for j in range(3)) for i in range(3))
    step=pre*Mat([[v.v] for v in f0])
    off=max(abs(v).upper() for v in step)
    assert norm<b("0.5") and off<rad/2
    print("Certified common root (t3,s,nu), radius",x["radius"],
          "scaled residual",off.str(6),"derivative error",norm.str(6),flush=True)
    return box,ys,hh,fb

if __name__=="__main__" and "--refine" in sys.argv:
    refine()


def isolate_density(T):
    bounds=[(".100",".104"),(".567",".572"),(".777",".782"),(".928",".934")]
    out=[]
    for lo,hi in bounds:
        lo,hi=Q(lo),Q(hi)
        sg=sign(T(b(lo)))
        assert sg*sign(T(b(hi)))==-1
        while hi-lo>Q(1,10**58):
            mid=(lo+hi)/2
            sm=sign(T(b(mid)))
            if sm==0:break
            if sm==sg:lo=mid
            else:hi=mid
        ll,hh=b(lo),b(hi)
        X=(ll+hh)/2+Ball(0,((hh-ll)/2).upper())
        nz(T.derivative()(X))
        out.append(X)
    assert all(out[i]<out[i+1] for i in range(3))
    return out

def sqnorm(j):
    return (j+1)/Ball((2*j+3)*(j+2))

def build():
    box,Yh,Hh,ms=common_root()
    t3,s,nu=box
    moments=[m.v/s**7 for m in ms]
    T=sum((Poly(JAC[j])*(moments[j]/sqnorm(j)) for j in range(5)),Poly([0]))
    gamma=nz(T[4])
    beta=-moments[8]/nz(JAC[8][-1])
    tau=nz(beta/gamma)
    rt=isolate_density(T)
    print("Four distinct real density roots:",[x.str(15) for x in rt],flush=True)
    newx0=[s*y.v for y in Yh]
    full=[Z,*newx0,rt[0],rt[1],b(1),rt[2],rt[3]]
    assert len(full)==15
    for i,a in enumerate(full):
        for q in full[:i]:nz(a-q)
    M=[hull([q for j,q in enumerate(full) if j!=i]).integral()(b(1))
       for i in range(15)]
    W=[nz((v+tau)/prod(nz(a-q) for j,q in enumerate(full) if j!=i))
       for i,(a,v) in enumerate(zip(full,M))]
    # Two actual old copy nodes in addition to the true origin. Their
    # exact evaluation and integration rows are from the fixed bank.
    a1,a2=1-rt[2],1-rt[3]
    B=hull([Z,a1,a2])
    F=B*B
    sigma=F.derivative()
    U=lambda y: nz(r.ba(r.U,y)*(1+nu*y))
    # Bind all physical amplitudes and the actual causal prefix.
    yl,gl,hl,Ahat,target=r.literal(T2,t3,1)
    assert 0 in hl[-1]-Hh[-1].v
    for i,X in enumerate(newx0,1):
        hp=-X*U(X/s)/(gamma*nz(M[i]+tau))
        assert 0 in hp-Hh[i-1].v
    ys=yl+[full[10]/s,full[11]/s]
    g=gl+[Z,Z]
    h=hl+[nz(-full[j]*U(full[j]/s)/(gamma*nz(M[j]+tau))) for j in (10,11)]
    wr=[W[0],W[1]/2,W[2],W[1]/2,*W[3:12]]
    assert len(wr)==len(ys)==len(g)==len(h)==13
    ff=[[y**k for y in ys] for k in range(6)]+[g,h,[a*k for a,k in zip(ys,h)],
         [y**6 for y in ys],[a**2*k for a,k in zip(ys,h)],[a**3*k for a,k in zip(ys,h)]]
    Ahat=[rr+[Z,Z] for rr in Ahat]
    for i in (11,12):
        V=Mat([f[:12] for f in ff])
        nz(V.det())
        vals=target(ys[i],g[i],h[i])
        Ahat.append(list(V.solve(Mat([[v] for v in vals])))+[Z])
    assert all(0 in dot(row,ft)-v for i,row in enumerate(Ahat)
               for ft,v in zip(ff,target(ys[i],g[i],h[i])))
    assert all(Ahat[i][j].is_zero() for i in range(13) for j in range(i+1,13))

    # Reverse the signed weighted transpose, correct the earliest forward
    # new column, then feed the actual old decoder into every suffix row.
    R=[[s*wr[j]*Ahat[j][i]/nz(wr[i]) for j in range(13)] for i in range(13)]
    xr=[1-s*y for y in ys]
    sig=[sigma(x) for x in xr]
    div=nz(sig[-1])
    for i,row in enumerate(R):row[-1]+=(F(xr[i])-dot(row,sig))/div
    assert all(0 in dot(row,sig)-F(x) for x,row in zip(xr,R))
    for i in range(13):
        de=[wr[j]*R[j][i]/(s*wr[i]) for j in range(13)]
        assert all(0 in dot(de,ft)-v for ft,v in zip(ff,target(ys[i],g[i],h[i])))
    bank=json.loads((RESEARCH/"dirk13-two-free-copy-eight-bank/generic-eight.json").read_text())
    ratio=a2/nz(a1)
    def cp(v):
        p,q=map(Poly,v)
        return p(ratio)/nz(q(ratio))
    A=[[a1*cp(v) for v in rr]+[Z]*13 for rr in bank["A"]]
    DD=[[cp(v)/a1**j for v in rr] for j,rr in enumerate(bank["D"])]
    cc=[a1*cp(v) for v in bank["c"]]
    R=[row[::-1] for row in R[::-1]]
    xr.reverse()
    wr.reverse()
    for x,row in zip(xr,R):
        p=[x**(j+1)/(j+1)-dot(row,[v**j for v in xr]) for j in range(6)]
        A.append([dot(p,c) for c in zip(*DD)]+row)
    bb=[W[12],Z,Z,Z,Z,W[13],Z,W[14]]+wr
    cc+=xr
    assert len(A)==len(bb)==len(cc)==21
    assert all(A[i][j].is_zero() for i in range(21) for j in range(i+1,21))
    assert all(0 in esum(row)-x for row,x in zip(A,cc))
    assert sum(0 not in w for w in bb)==16
    assert all(0 in dot(bb,[u**j for u in cc])-b(1)/(j+1) for j in range(14))
    bush=nz(15*dot(bb,[x**14 for x in cc])-1)
    assert 0 in bush-15*tau
    print("21 literal causal rows, 16 live physical weights at 15 labels; all restore guards and 156 reverse reads.")
    print("Strict normalized order-fifteen bush = 15 tau:",bush.str(23))
    return A,bb

@cache
def parts(n,m=1):
    return [()] if not n else [(j,*v) for j in range(m,n+1) for v in parts(n-j,j)]

def rooted(A,bw):
    ids=[[]]
    col=[]
    dens=[]
    for n in range(1,15):
        ids.append([])
        for p in parts(n-1):
            for children in itertools.product(*[itertools.combinations_with_replacement(ids[j],p.count(j))
                                                for j in sorted(set(p))]):
                t=tuple(u for k in children for u in k)
                v=[b(1)]*21
                for u in t:v=[a*z for a,z in zip(v,col[u])]
                density=n*prod(dens[u] for u in t)
                assert 0 in density*dot(v,bw)-1,(n,t)
                ids[n].append(len(dens))
                dens.append(density)
                col.append([dot(row,v) for row in A] if n<14 else None)
        print("Literal rooted order",n,"enclosures:",len(ids[n]),flush=True)
    assert len(dens)==53272
    print("All 53,272 literal rooted conditions through order fourteen independently enclosed.",flush=True)

if __name__=="__main__" and "--refine" not in sys.argv:
    ctrl=build()
    if "--all-trees" in sys.argv:
        rooted(*ctrl)
