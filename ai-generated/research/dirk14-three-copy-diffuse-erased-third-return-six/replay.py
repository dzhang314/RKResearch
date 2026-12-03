#!/usr/bin/env python3
from pathlib import Path
from hashlib import sha256
import sys
import sympy as S
rdir=Path(sys.argv[1]).resolve() if len(sys.argv)==2 else Path(__file__).resolve().parents[1]
d=rdir/"dirk13-two-free-copy-eight-bank"
m=(d/"SHA256SUMS").read_bytes()
assert sha256(m).hexdigest()=="c1af631fc070c8e10242c6934f521d24bc098f97835e4e963e856ff2746069fb"
for line in m.decode().splitlines():
    h,n=line.split(maxsplit=1)
    assert sha256((d/n).read_bytes()).hexdigest()==h

K=S.QQ.algebraic_field(S.sqrt(5))
q=lambda a,b=1: K.convert(S.Rational(a,b))
alpha=K.convert(S.sqrt(5))
one,zero=K.one,K.zero
def plus(A,B):
    return [(A[i] if i<len(A)else zero)+(B[i] if i<len(B)else zero) for i in range(max(len(A),len(B)))]
def times(A,B):
    out=[zero]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):
            out[i+j]+=a*b
    return out
def scale(A,s):return [s*a for a in A]
def val(A,x):
    s=zero
    for a in reversed(A):s=s*x+a
    return s
def prod(A):
    s=one
    for a in A:s*=a
    return s
def hull(xs):
    out=[one]
    for x in xs:out=times(out,[-x,one])
    return out
def fit(xs,ys):
    out=[zero]
    for i,(x,y) in enumerate(zip(xs,ys)):
        h=hull(xs[:i]+xs[i+1:])
        out=plus(out,scale(h,y/val(h,x)))
    return out
def J(A):return [zero]+[a/(i+1)for i,a in enumerate(A)]
def inte(A):return sum((a/(i+1)for i,a in enumerate(A)),zero)
def dot(A,B):return sum((a*b for a,b in zip(A,B)),zero)
def numtaps(xs,targets):
    res=[]
    for i,x in enumerate(xs):
        r=hull(xs[:i]+xs[i+1:])
        res.append(dot(r,targets)/val(r,x))
    return res
def det(T):
    T=[list(a)for a in T]
    d=one
    for i in range(len(T)):
        p=next((j for j in range(i,len(T)) if T[j][i]),None)
        if p is None:return zero
        if p!=i:T[i],T[p]=T[p],T[i];d=-d
        a=T[i][i];d*=a
        for j in range(i+1,len(T)):
            t=T[j][i]/a
            T[j]=[c-t*b for c,b in zip(T[j],T[i])]
    return d

r=(3-alpha)/2;u=q(1,2);v=r+1;s=q(1,10)
assert r*r-3*r+1==zero and v==-r*(r+1)/(r*r-4*r+1)
fixed=[zero,s,s*r,s*v,*[q(i,17)for i in range(1,6)],q(1),q(2,3),q(1,3)]
assert len(fixed)==12 and len(set(fixed))==12 and s*u not in fixed
hull12=hull(fixed)
last=inte([zero]+hull12)/inte(hull12)
active=fixed+[last]
assert len(set(active+[s*u]))==14 and inte(hull(active))==zero
it=[inte(hull(active[:i]+active[i+1:]))/prod(y-t for t in active if t!=y) for i,y in enumerate(active)]
mass=dict(zip(active,it))
assert all(it)
assert all(dot(it,[x**j for x in active])==q(1,j+1) for j in range(14))
assert dot(it,[x**14 for x in active])!=q(1,15)
xs=[zero,s,s*r,s*u,s*v,s*v,*[q(i,17)for i in range(1,6)],last]
ys=[x/s for x in xs]
w=[mass.get(x,zero)for x in xs]
w[4]/=2;w[5]/=2
assert w[3]==zero and all(w[:3]+w[4:]) and w[4]+w[5]==mass[s*v]
assert all(x not in [q(1),q(2,3),q(1,3)] for x in xs)
print("Exact degree-thirteen scalar attachment on thirteen active sites, with one erased proper donor and a live repeated pair.")

old=[q(1),q(2,3),q(1,3)]
B=hull(old)
Bv=[val(B,x)for x in xs]
proper=[x for x in dict.fromkeys(xs) if x]
assert len(proper)==10
def card(x):
    return val(B,x)*prod(x-y for y in proper if y!=x)
h0=one/6
gr=r**3*(r-2)*(u-1)/(6*(r-u)*(2*r-1))
A4=r*r-4*r+1; Kr=5*r*r-14*r+5
gv=r**3*(r-2)*(r+1)**2*(u-1)*Kr/(6*A4**4*(u-v))
lam=fit([xs[1],xs[2]],[w[1]*h0*card(xs[1]),w[2]*gr*card(xs[2])])
assert len(lam)==2 and lam[1]
pool={x:val(lam,x)/card(x) for x in proper}
assert all(pool.values())
G=[pool.get(x,zero) for x in xs]
G[4]=w[4]*gv;G[5]=pool[xs[5]]-G[4]
g2=G[5]/w[5]
assert g2!=gv and G[3] and G[4] and G[5]
assert all(sum((Bv[i]*G[i]*ys[i]**j for i in range(12)),zero)==zero for j in range(8))

# Raw rows. No scalar weight at u appears in any denominator.
rr1=(r**3/6-gr)/(r-1)
rr2=(r**3/3-r*r/2+gr)/(r*(r-1))
D3=fit([one,r],[q(3,2),(rr1+rr2*r**3-r**4/4)/gr])
M0=fit([one,r],[q(1,2),rr1/(6*gr)+rr2])
assert val(D3,u)==1+r
D4=fit([one,r,u],[q(9,5),(rr1+rr2*r**4-r**5/5)/gr,1+r+r*r])
su0,su1,sur=one/r,-one/(r-1),one/(r*(r-1))
du=val(M0,u)-su1*h0-sur*gr
M1=fit([one,r,u],[q(1,2),rr1/(6*gr)+r*rr2,su1*h0+r*sur*gr+u*du])
R=[[zero]*12 for _ in range(6)]
R[1][0]=w[1]/(2*w[0]);R[1][1]=q(1,2)
for j,tap in enumerate([r-rr1-rr2,rr1,rr2]):R[2][j]=w[2]*tap/w[j]
for j,tap in enumerate([su0,su1,sur]):R[3][j]=G[3]*tap/w[j]
R[3][3]=du
def vtot(g):return numtaps([zero,one,r,v],[v,v*v/2,v**3/3+g,v**4/4+g*val(D3,v)])
sv=vtot(gv)
for j,a in zip((0,1,2,4),sv):R[4][j]=w[4]*a/w[j]
R[4][3]=(G[4]*val(M0,v)-dot(R[4],G))/G[3]
assert R[4][3]
D5=fit([one,r,u,v],[(dot(R[i],[w[j]*ys[j]**5 for j in range(12)])-w[i]*ys[i]**6/6)/G[i]for i in range(1,5)])
M2=fit([one,r,u,v],[dot(R[i],[G[j]*ys[j]**2 for j in range(12)])/G[i] for i in range(1,5)])
tv=vtot(g2)
rhs0=g2*val(M0,v)-dot(tv,[zero,h0,gr,gv])
rhs1=g2*val(M1,v)-dot(tv,[zero,h0,r*gr,v*gv])
tapU=(v*rhs0-rhs1)/(v-u)
selfV=(rhs0-tapU)/(g2-gv)
for j,a in zip((0,1,2,4),tv):R[5][j]=w[5]*a/w[j]
R[5][4]-=w[5]*selfV/w[4]
R[5][5]=selfV
R[5][3]=w[5]*tapU/G[3]
assert R[4]!=R[5] and R[5][3]
assert all(R[i][j]==zero for i in range(6)for j in range(i+1,12))
dgs=[[zero],[zero],[one],D3,D4,D5]
mgs=[M0,M1,M2]
for i,y in enumerate(ys[:6]):
    for j,p in enumerate(dgs):
        assert dot(R[i],[a*Y**j for a,Y in zip(w,ys)])==w[i]*y**(j+1)/(j+1)+G[i]*val(p,y)
    for j,p in enumerate(mgs):
        assert dot(R[i],[a*Y**j for a,Y in zip(G,ys)])==G[i]*val(p,y)
print("All 54 literal raw low reads pass in the quadratic field, with distinct chronological v rows and differing true g heights.")

# Two original scalar-polynomial high target spaces retain the true raw early outputs.
for kFF in (0,1):
    vals=[dot(R[i],[w[j]*ys[j]**6 if not kFF else G[j]*ys[j]**3 for j in range(12)])-
           (w[i]*ys[i]**7/7 if not kFF else zero) for i in range(6)]
    assert vals[0]==zero
    nom=fit(xs[1:5],[vals[1]*card(xs[1]),vals[2]*card(xs[2]),vals[3]*card(xs[3]),(vals[4]+vals[5])*card(xs[4])])
    high=vals+[val(nom,x)/card(x) for x in xs[6:]]
    assert all(sum((Bv[i]*high[i]*xs[i]**j for i in range(12)),zero)==zero for j in range(4))
features=[[w[i]*ys[i]**j for j in range(7)]+[G[i]*ys[i]**j for j in range(4)] for i in range(11)]
assert det(features)
def deriv(p):return [j*p[j]for j in range(1,len(p))]
assert val(B,last)*val(deriv(B),last)
print("Both high raw targets are BP3-annihilating, the preanchor features are independent, and the restore pivot is live.")
