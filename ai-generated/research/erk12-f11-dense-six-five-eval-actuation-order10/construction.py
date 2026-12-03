"""Eight actual raw stages using two old primitive discrepancies."""
from pathlib import Path
from hashlib import sha256
import os,sys
from math import prod
from functools import lru_cache
from fractions import Fraction
from flint import arb,fmpq,ctx
HERE=Path(__file__).resolve().parent
repo=Path(os.environ.get("RK_RESEARCH_DIR",HERE.parent))
base=repo/"erk12-f11-real-dense-six-three-contacts"
content=(base/"MANIFEST.sha256").read_bytes()
assert sha256(content).hexdigest()==(HERE/"head.sha256").read_text().strip()
for line in content.decode().splitlines():
    dg,f=line.split()
    assert sha256((base/f).read_bytes()).hexdigest()==dg
sys.path.insert(0,str(base))
import model as md
from model import build as head,ev,prim,div,checkzero
from flint import fmpq_poly
import sympy as sp
ctx.prec=1600
ca,cb=md.ival[1][0]
ca,cb=md.rat(ca),md.rat(cb)
p0=fmpq_poly([md.rat(c)for c in reversed(sp.Poly(md.f,md.T).all_coeffs())])
assert p0(ca)*p0(cb)<0
want=p0(ca)>0
for _ in range(650):
    cc=(ca+cb)/2
    if (p0(cc)>0)==want:ca=cc
    else:cb=cc
to_rat=lambda u:sp.Rational(int(u.numerator),int(u.denominator))
md.ival[1]=((to_rat(ca),to_rat(cb)),1)
assert p0(ca)*p0(cb)<0 and cb-ca < fmpq(1,10**325)
from profiles import graft,multisets,size,density,rank_lower

Z,O=arb(0),arb(1)
def q(t):
    r=Fraction(str(t)); return arb(fmpq(r.numerator,r.denominator))
def pmul(f,g):
    h=[Z]*(len(f)+len(g)-1)
    for i,u in enumerate(f):
        for j,v in enumerate(g):h[i+j]+=u*v
    return h
def pnodes(xs):
    return prod_poly(([-x,O] for x in xs))
def prod_poly(gg):
    p=[O]
    for f in gg:p=pmul(p,f)
    return p
def dot(x,y):
    return sum((a*b for a,b in zip(x,y)),Z)
def solve(M,Y):
    K=[list(r)+[y]for r,y in zip(M,Y,strict=True)]
    n=len(K[0])-1
    p=[];mins=arb(10**100)
    for j in range(n):
        k=len(p)
        I=[i for i in range(k,len(K))if 0 not in K[i][j]]
        if not I:continue
        i=max(I,key=lambda i:abs(float(K[i][j].mid())))
        K[k],K[i]=K[i],K[k]
        z=K[k][j]
        if abs(z).lower()<mins:mins=abs(z).lower()
        K[k]=[v/z for v in K[k]]
        for i in range(k+1,len(K)):
            a=K[i][j];K[i]=[v-a*w for v,w in zip(K[i],K[k],strict=True)]
        p.append(j)
    for r in K[len(p):]:
        assert 0 in r[-1],("inconsistent",len(p),r[-1])
    x=[Z]*n
    for r,j in reversed(list(zip(K,p))):x[j]=r[-1]-dot(r[:n],x)
    for a,b in zip(M,Y,strict=True):checkzero(dot(a,x)-b)
    return x,p,mins

def build(verify=False):
    A,D,c=head(1,-1)
    rho=q("3/4")
    A=[[rho*x for x in r]for r in A]
    D=[[x/rho**j for x in r]for j,r in enumerate(D)]
    c=[rho*x for x in c]
    raw=list(map(q,("1/20","3/20","1/4","2/5","1/2","3/5","19/20","1")))
    T=[O-x for x in raw]
    ix=[0,7,8,9,10]
    old=[c[i]for i in ix]
    bad=old[1:3]
    nodes=old+raw
    assert all(0 not in (u-v)for i,u in enumerate(nodes)for v in nodes[:i])
    ell=[]
    for a in bad:
        pp=pnodes([o for o in old if 0 not in a-o])
        ell.append([div(z,ev(pp,a))for z in pp])
    W=[]
    for i,u in enumerate(nodes):
        pp=pnodes(nodes[:i]+nodes[i+1:])
        W.append(div(prim(pp,O),ev(pp,u)))
    assert all(0 not in w for w in W)
    for j in range(13):checkzero(dot(W,[u**j for u in nodes])-O/(j+1))
    b=[Z]*11
    for i,w in zip(ix,W[:5],strict=True):b[i]=w
    la=W[5:];b+=la
    R=[]
    for i,a in zip(ix[1:3],bad,strict=True):
        R.append([prim(list(pp),a)-v for pp,v in zip(zip(*D),A[i]+[Z]*(11-i),strict=True)])
    K5=pnodes(old);K3=pnodes([old[i]for i in (0,3,4)])
    expr=pmul([-O,O],[O,Z,O])
    delta=[]
    for i,x in enumerate(raw):
        Np=prod((x-y for j,y in enumerate(raw)if j!=i),start=O)
        delta.append(div(ev(expr,x),ev(K5,x)*Np))
    scale=div(-la[6]*T[6]**2/2,delta[6]);delta=[scale*v for v in delta]
    for j in range(3):checkzero(dot(delta,[ev(K5,x)*x**j for x in raw]))
    Fm=[[la[i]*x**k for i,x in enumerate(raw)]for k in range(6)]+[delta,[v*x for v,x in zip(delta,raw,strict=True)]]
    U=[];up=[]
    for a,m,L in zip(bad,W[1:3],ell,strict=True):
        Cmin=-dot(delta,[ev(L,x)for x in raw])
        v,ps,mi=solve(Fm,[m*a**k for k in range(6)]+[Cmin,a*Cmin])
        assert len(ps)==8
        up.append(mi)
        U.append(v)
    # These low and high equations are on every K3 P3 basis vector.
    P=[pmul(K3,[Z]*j+[O])for j in range(4)]
    H=[[ev(f,x)+sum(U[j][i]*ev(f,a)for j,a in enumerate(bad))
        for i,x in enumerate(raw)]for f in P]
    assert rank_lower(H)==4
    W0=[w*x for w,x in zip(la,T,strict=True)]
    W1=[w*x*x/2+v for w,x,v in zip(la,T,delta,strict=True)]
    checkzero(W1[6]);checkzero(W1[7])
    B=[[Z]*8 for i in range(8)]
    rows=[(i,j) for j in range(7) for i in range(j+1,8)]
    G=[];Y=[]
    for j0 in range(7):
        G.append([la[i]if j==j0 else Z for i,j in rows]);Y.append(W0[j0])
        if j0<6:
            G.append([la[i]*T[i]if j==j0 else Z for i,j in rows]);Y.append(W1[j0])
    Tc=[O,-O]
    for l,g in (([w*x*x for w,x in zip(la,T,strict=True)],3),(W1,6)):
        for f,h in zip(P,H,strict=True):
            G.append([l[i]*h[j]for i,j in rows])
            Y.append(prim(pmul(pmul(pmul(f,Tc),Tc),Tc),O)/g)
    ans,ps2,mi2=solve(G,Y)
    assert len(ps2)==len(G)==21
    for (i,j),v in zip(rows,ans,strict=True):B[i][j]=v
    assert len(rows)==28 and min(up)>q("1/100000")
    assert mi2>q("1/100000000")
    assert q(".22065")<W[1]<q(".22066")
    assert q("-.01766")<W[2]<q("-.01765")
    assert delta[6]<-q("0.00001")
    assert not (0 not in delta[7])
    if verify:
        print("pinned exact dense-six head; five distinct evaluation contacts; two actual nonliteral means")
        print("thirteen scalar labels; exact cardinal moment budget through degree twelve")
        print("two original 8x8 contact/mark solves with pivots > 1e-5")
        print("21 independent chronological equations in 28 physical taps, pivots > 1e-8")
        print("old nonliteral-contact weights in (.22065,.22066) and (-.01766,-.01765)")
    A0=[list(r)for r in A]
    for i,x in enumerate(raw):
        oldrow=[prim(list(f),x)-sum(B[i][k]*ev(list(f),raw[k])for k in range(i))+
                sum(U[j][i]*R[j][h]for j in range(2)) for h,f in enumerate(zip(*D))]
        A.append(oldrow+B[i][:i])
        A0.append([z-sum(U[j][i]*R[j][h]for j in range(2))
                   for h,z in enumerate(oldrow)]+B[i][:i])
        checkzero(sum(A[-1])-x)
    assert [len(r)for r in A]==list(range(19))
    assert all(any(0 not in (x-y)for x,y in zip(A[i],A[j]+[Z]*(i-j),strict=True))
               for i in range(19)for j in range(i))
    return A,b,c+raw,D,R,U,B,A0

if __name__=='__main__':
    build(True)
