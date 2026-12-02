"""Actual raw rows and independent size-four old-word residual, no future tap."""
from itertools import product
from live import *

def dot(a,b):
    return sum((x*y for x,y in zip(a,b)),z)
def chk(a,b):
    q=a-b
    assert 0 in q and abs(q)<aQ("1e-45"),q
def solve(A,b):
    R=[list(r)+[y]for r,y in zip(A,b)]
    for j in range(len(A)):
        i=next(k for k in range(j,len(A))if 0 not in R[k][j])
        R[j],R[i]=R[i],R[j]
        w=R[j][j];R[j]=[v/w for v in R[j]]
        for i in range(len(A)):
            if i!=j:
                w=R[i][j];R[i]=[a-w*b for a,b in zip(R[i],R[j])]
    return [r[-1]for r in R]

p,s,u,w,t,r=Y
q=b*(b-a)/(a*(2-3*a))
da,db=-a*a/2,a*q-b*b/2
A0=-a*(3*b-2)/2
gam=3*a*b-2*a-2*b+3
assert all(0 not in k for k in (a,b,a-b,3*a-2,3*b-2,da,db,A0))
C=[z,a,b,o]
D=[z,da,db,z]
A=[[c**j for c in C]for j in range(3)]+[D]
p1=solve([v[:3]for v in A[:3]],[o,o/2,o/3])
chk(dot(p1,D),z)
Y0=Y[:3]; prior=[s,u,w,t]
Taps=[
    [d["g"],d["k"],d["eps"]],
    [z],
    [d["beta"]],
    list(d["tW"]),
    d["tT"],
    d["tR"]
]
B=[]
for j,(y,tp) in enumerate(zip(Y,Taps)):
    rhs=[y**(i+1)/(i+1)-dot(tp,[v**i for v in prior])for i in range(3)]+[z]
    row=solve(A,rhs)
    B.append(row)
    chk(dot(row,[c*d for c,d in zip(C,D)]),A0*dp[j])
    chk(dot(row,[c**3 for c in C])+dot(tp,[v**3 for v in prior])-y**4/4,P[j]+gam*dp[j])
    chk(row[3],y**3-y*y-dot(tp,[-2*v+3*v*v for v in prior]))
p2=[2*q-h for q,h in zip(B[0],p1+[z])]+[2*c for c in Taps[0]]
assert 0 not in p2[-1]
def lag(i,y):
    return prod((y-x)/(Y0[i]-x)for j,x in enumerate(Y0)if j!=i)
d0,dt=dp[0],dp[4]
f=[z,(d0*t-dt/t)/(t-1),(dt/t-d0)/(t-1)]
chi=d0+o/6
assert 0 not in chi
imp=[ev(f,v)-dp[j]for v,j in zip(prior,[1,2,3,4])]
T=[-J(f,y)+dot(a,imp)for y,a in zip(Y,Taps)]
amps=[v[3]for v in B[:4]]
def bound(y):
    return sum(gc[j]*lag(j,y)*(T[j]+amps[j]*chi)for j in range(3))
Wres=gc[3]*(T[3]+amps[3]*chi)-bound(w)
Ew=prod(d["full"][3]-c for c in d["full"][:3])
chk(Wres,-Ew*out[-1])
assert 0 not in Wres
# t,r may split the two actual p copies; w does not.
for j in (4,5):amps.append((bound(Y[j])/gc[j]-T[j])/chi)
def actual(j):
    bb=B[j]; h=bb[3]; pp1=(h+amps[j])/2;pp2=(h-amps[j])/2
    T=Taps[j]
    return bb[:3]+[pp1]+T[:3]+[pp2]+T[3:]
Araw=[[],[a],[b-q,q],p1,B[1],B[2]+Taps[2],B[3]+Taps[3],p2,actual(4),actual(5)]
Ctrue=[z,a,b,o,s,u,w,o,t,r]
assert all(len(row)==i for i,row in enumerate(Araw))
assert all(0 not in v for row in Araw[3:]for v in row)
W={"":([o]*10,[o])}
for j in range(1,5):
    for sig0 in product("LY",repeat=j):
        sig="".join(sig0)
        v,f=W[sig[1:]]
        if sig[0]=="L":
            v=[dot(a,v)for a in Araw]
            f=[z]+[a/(i+1)for i,a in enumerate(f)]
        else:
            v=[c*a for c,a in zip(Ctrue,v)]
            f=[z]+f
        W[sig]=v,f
        if j<=3:
            for k in range(3,10):chk(v[k],ev(f,Ctrue[k]))
assert 0 not in (W["LYLY"][0][3]-W["LYLY"][0][7])-(W["LYYY"][0][3]-W["LYYY"][0][7])/2
# Genuine fourth discrepancies from independently decoded actual coordinates.
Dsites=[z,p,t,r]
card=[]
for i,y in enumerate(Dsites):
    pp=nd(x for j,x in enumerate(Dsites)if j!=i)
    card.append([a/ev(pp,y)for a in pp])
fails=[]
for sig,(v,f) in W.items():
    if len(sig)!=4:continue
    vp=(v[3]+v[7])/2
    vo=[v[0],vp,v[8],v[9]]
    ocoeff=[sum(g*q[i]for g,q in zip(vo,card))for i in range(4)]
    e=[a-b for a,b in zip(f,ocoeff+[z])]
    k,j=solve([[P[0],dp[0]],[P[4],dp[4]]],[ev(e,p),ev(e,t)])
    phi=[k*a+j*b for a,b in zip(P,dp)]
    for y,vi,pv in zip(Y,[vp,v[4],v[5],v[6],v[8],v[9]],phi):
        chk(ev(f,y)-vi,pv)
    ch=(v[3]-v[7])/2
    chk(ch,ev(e,p)-k/4+j/6)
    eps=[ev(e,y)-phi[i]for i,y in enumerate(Y[1:5],1)]
    val=[-J(e,y)+dot(t,eps)+hh*ch for y,t,hh in zip(Y,Taps,amps)]
    for a in (3,4,5):
        res=gc[a]*val[a]-sum(gc[i]*lag(i,Y[a])*val[i]for i in range(3))
        if a!=3:chk(res,z)
        elif 0 not in res:fails.append((sig,1 if res>0 else -1))
print("strict physical p1,s,u,w,p2,t,r rows: all 14 cubic words and 16 old fourth deficits bind, both actual shared chi splits paid")
assert fails
print("causally unavailable own-w chi split is genuinely required; original failing fourth words",fails)
