"""Outward old/last contacts for the invariant necessary D5 band."""
from hashlib import sha256
from pathlib import Path
from runpy import run_path

pr=Path(__file__).resolve().parent.parent / "dirk14-degree-seven-half-trapezoid-local-origin-order13"
assert sha256((pr/"SHA256SUMS").read_bytes()).hexdigest()==(
    "0dbd3436f432cf518b0ceb4969c2fd72b38cf52012143954010bcde3e04bdef9"
)
assert sha256((pr/"replay.py").read_bytes()).hexdigest()==(
    "a150de4b74bd9d912a12bb9ce15aa9088b278bed268e14a4b65286f0ed45f5e4"
)
D=run_path(str(pr/"replay.py"))
B,O,Z,J,hull,im,mul,dot,T,apply,solve,ev,nz,intersects=(D[k] for k in
    ("B","O","Z","J","hull","im","mul","dot","T","apply","solve","ev","nz","intersects"))
oc,h,g,A,S=D["enclosed_old"]()
ox,_,z=D["shape"](oc)
# The old branch and its freely chosen fifth measured clock are
# filled exactly as in the independently verified order-13 fold.
newold=O-ox[-1]
for a in oc:
    nz(newold-a)
oc.append(newold)
h.append(Z)
g.append(Z)
cp=lambda j:[c**j for c in oc]
hp=lambda j:[a*c**j for a,c in zip(h,oc)]
d=hp(3)
oldcols=[cp(j) for j in range(7)]+[hp(0),hp(1),hp(2),g,d]
A.append(solve(oldcols,[newold**(j+1)/(j+1) for j in range(7)]+[Z]*4+[ev(S,newold)]))
columns=[cp(j) for j in range(8)]+[hp(0),hp(1),hp(2),g]
Q=T(columns)
decoder=T([solve(Q,[O if i==k else Z for i in range(12)])[:8] for k in range(12)])
rho6=[x-y/7 for x,y in zip(apply(A,cp(6)),cp(7))]
V=[apply(decoder,a) for a in (d,mul(oc,d),rho6)]
for a in V:
    for c in ox:
        intersects(ev(a,O-c),Z)
U=[a[5:] for a in V]
det=sum(U[0][i]*(U[1][(i+1)%3]*U[2][(i+2)%3]-U[1][(i+2)%3]*U[2][(i+1)%3])
        for i in range(3))
nz(det)
print("The three actual decoded d, c*d and sixth-primitive residuals span BP2; the physical old minor is live.",flush=True)

mu=hull(ox+[z])
m=[im(mu,j) for j in range(9)]
H=[[m[i+j] for j in (1,2,3)] for i in range(3)]
a=solve(H,[-m[i+5] for i in range(3)])
P5=[Z]+a+[Z,O]
JP5=J(P5)
f=[dot(JP5,m[i:i+len(JP5)]) for i in range(2)]
assert B("-0.000004075056")<f[0]<B("-0.000004075054")
assert B("-0.000003002506")<f[1]<B("-0.000003002504")
print("At the fixed old/last shape both invariant JP5 moments are strictly negative:",flush=True)
print("integral mu*JP5 in (-0.000004075056,-0.000004075054); integral Y*mu*JP5 in (-0.000003002506,-0.000003002504).",flush=True)
