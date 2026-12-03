from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from functools import lru_cache
from math import prod
from pathlib import Path
from runpy import run_path

p=Path(__file__).resolve().parents[1]/"dirk14-varying-origin-clean-ninth-old"/"replay.py"
assert sha256(p.read_bytes()).hexdigest()=="8ce7eabd94e1cd6e8905f5c700f8d10f43acc9a08013a0667efbc78d0c1568b1"
o=StringIO()
with redirect_stdout(o):m=run_path(str(p))
assert o.getvalue()==p.with_name("expected.txt").read_text()
bb,Z,O,nz,check,Q,form,solve,dot,tr,tree,hull,integ,pp,JP,polyadd,subtract,isolate,S=[m[k]for k in
    ("bb","Z","O","nz","check","Q","form","solve","dot","tr","tree","hull","integ","pp","JP","polyadd","subtract","isolate","S")]
C=m["C8"];F6=m["F6"]
P,U,mu,eps,eta=[m[k]for k in ("P","U","mu","eps","eta")]
Qp=subtract([Z]+P,[Z,Z]+P)
H6=hull(C[1:7])
JQ,JU=JP(Qp),JP(U)
B=[([Z]*j)+[mu*p for p in P]for j in range(4)]+[U,[Z]+U,H6]
pad=lambda L:L+[Z]*(7-len(L))
W=tr([pad(f)for f in B])
b=solve(W,pad(JQ)); c=solve(W,pad(JU))
xi=nz(b[-1]);assert bb("-960")<xi<bb("-958")
for i,v in enumerate((Z,Z,Z,Z,-O,O,Z)):check(c[i]-b[i]-v)
BQ=lambda T:b[4]+b[5]*T

s=S.Symbol("T")
p0=S.Poly(sum(S.Rational(str(a))*s**i for i,a in enumerate(m["pq"])),s).as_expr()
J=lambda f:S.Poly(f,s).integrate().as_expr()
assert S.expand(J(s*(1-s)*p0)-2*s*s*(s-1)**2*(85*s*s-148*s+60)/15)==0
t=(74*O-2*bb(94).sqrt())/85
assert bb(".64246")<t<bb(".64247")
check(pp(JQ,t));nz(pp(Qp,t))
e=(integ([Z]+U,t)-integ([Z]+Qp,t)/2)/nz(integ(U,t))
assert bb(".82123")<e<bb(".82124")
assert all(abs(e-x).lower()>bb(".021")for x in C)
assert all(abs(t-x).lower()>bb(".157")for x in [Z,bb(Q(4,5)),e,O])
s9=e-O
ue=pp(U,e);hh=mu*pp(P,e)
delta_gap=-xi*nz(pp(H6,e))/nz(BQ(e))
assert bb(".07392")<delta_gap<bb(".07393")
delta=ue-delta_gap
q=integ(U,t)/nz(delta_gap)
k=integ(JQ,t)/nz(eta)
assert bb("1.06303")<k<bb("1.06305")
assert bb(".55504")<q<bb(".55508")

B7=F6[:3]+[[x*y for x,y in zip(C,F6[2],strict=True)],F6[3],[x*y for x,y in zip(C,F6[3],strict=True)]]
theta=[Z]+solve([L[1:7]for L in B7],[hh,e*hh,e*e*hh,e**3*hh,delta,e*delta])+[Z]
check(integ(Qp,e)-dot(theta,[pp(JQ,x)for x in C]))
check(integ(U,e)-dot(theta,[pp(JU,x)for x in C])-s9*delta_gap)
check(hh*hh-dot(theta,[x*x for x in F6[0]]))
C9=C+[e]
A8=[L[:i+1]for i,L in enumerate(m["A8"])]
M5=[[x**j for x in C]for j in range(6)]
M9=[e**j for j in range(6)]
fz=[hh,e*hh,e*e*hh,delta]
apply=lambda f:[dot(L,f)for L in A8]
T1=[e**(j+1)/(j+1)+dot(theta,[v-x**(j+1)/(j+1)for v,x in zip(apply(M5[j]),C,strict=True)])for j in range(6)]
T2=[dot(theta,apply(F))for F in F6]
row9=solve(M5+F6[:2],[x-s9*y for x,y in zip(T1+T2[:2],M9+fz[:2],strict=True)])+[s9]
for L,z,r in zip(M5+F6,M9+fz,T1+T2,strict=True):check(dot(row9,L)+s9*z-r)
assert abs(row9[5]).lower()>bb(".001")
R6=[V+[r]for V,r in zip(F6,fz,strict=True)]
assert form(tr([[x**j for x in C9]for j in range(6)]+R6),9)[0]==9

b0=m["B"]
a8=t*t/2-k/2-q*(e-dot(theta,C))
a0=t-k-a8-q*(1-sum(theta,start=Z))
row10=[a0+k*b0[0]]+[k*b0[i]-q*theta[i]for i in range(1,7)]+[a8,q,Z]
A=A8+[row9,row10]
CF=C9+[t]
for i,L in enumerate(A):
    assert len(L)==i+1
    check(sum(L,start=Z)-CF[i])
for j in range(7):check(dot(row10,[x**j for x in CF])-t**(j+1)/(j+1)-(k*eps if j==6 else Z))
for V in B7:check(dot(row10,V+[dot(theta,V),Z])-k*dot(b0,V))
print("Two literal causal new old rows: genuinely dirty rank-six ninth and marked tenth at a true self zero.")

X=S.Symbol("X")
J6=[bb(a)for a in reversed(S.Poly(S.jacobi(6,1,1,2*X-1),X).monic().all_coeffs())]
def scal(l):
    return t*pp(J6,O-l*t)-k*pp(J6,O-l)
Lb,Hb=Q(".60764"),Q(".60766")
lam=isolate(scal,str(Lb),str(Hb),95)
assert bb("8.628e-6")<pp(J6,O-lam)<bb("8.630e-6")
KY=lambda Y:(Y-O)*pp(J6,Y)
H8=lam**7*eps
nz(KY(O-lam));nz(KY(O-lam*t))
check(H8*KY(O-lam*t)-k*H8*KY(O-lam))
print("Independent real reflected-scale bracket matches both literal old size-eight print levels.")
@lru_cache(None)
def phi(T):
    if not T:return [O]*10
    return [prod(L,start=O)for L in zip(*([dot(a,phi(s))for a in A]for s in T),strict=True)]
F7full=[R+[dot(theta,R),Z]for R in B7]
F6full=[R+[Z]for R in R6]
M7=tr(F7full);r,ids,jp,_=form(M7,6)
assert r==6
M6=tr(F6full);r4,i4,_,_=form(M6,4)
assert r4==4
assert phi(())==[O]*10
counts=[0,0,0]
for n in range(1,9):
    for T in tree["trees"](n):
        f=[x-bb(Q(n,tree["den"](T)))*c0**(n-1)for x,c0 in zip(phi(T),CF,strict=True)]
        if n<=7:
            check(f[8]-dot(theta,f[:8]));check(f[9])
            g=solve([M7[i]for i in ids[:6]],[f[i]for i in ids[:6]])
            for x,L in zip(f,M7,strict=True):check(x-dot(L,g))
            counts[1]+=1
        if n<=6:
            g=solve([M6[i]for i in i4[:4]],[f[i]for i in i4[:4]])
            for x,L in zip(f,M6,strict=True):check(x-dot(L,g))
            counts[0]+=1
        if n==8:
            for i in (0,7,9):check(f[i]*KY(O-lam)-f[7]*KY(O-lam*CF[i]))
            counts[2]+=1
assert counts==[37,85,115]
assert form(tr([[x**j for x in CF]for j in range(6)]+F6full),10)[0]==10
assert abs(hh).lower()>bb(".001")
print("All 200 original old profiles, 115 true size-eight cross-reads on all three evaluation copies, F6/F7=4/6 and detector rank ten.")
