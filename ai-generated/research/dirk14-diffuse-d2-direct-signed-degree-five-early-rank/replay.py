#!/usr/bin/env python3
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import runpy
from flint import arb_mat, arb_poly

R=Path(__file__).resolve().parents[1]
D0=R/"dirk14-diffuse-d2-direct-signed-degree-five-full-donor-deflation"
M0=D0/"SHA256SUMS"
assert sha256(M0.read_bytes()).hexdigest()=="b9859c80968a22890ab27d85dced6b3296ab306a4da432be60aa54fcc0b7093c"
for l in M0.read_text().splitlines():
    h0,f0=l.split(maxsplit=1)
    assert sha256((D0/f0).read_bytes()).hexdigest()==h0
with redirect_stdout(StringIO()) as cap:
    P=runpy.run_path(str(D0/"replay.py"))
assert cap.getvalue()==(D0/"expected.txt").read_text()
V=P["P"]["V"]
six=P["lo2"]
for n0 in ("W","B","I","Z","X","jacs","nz","eq","monic_div","der","hull","pe","t6","exact","fit","eta",
           "pd","pp","G","o"):
    globals()[n0]=V[n0]

def pstar(a,b):
    J5,J6=map(arb_poly,jacs[5:7])
    pp,rr=monic_div(J6-J5*(J6(b)/nz(J5(b))),(X-a)*(X-b))
    for v in rr:eq(v)
    return pp*X
def early_pair(t,a,b):
    ys,gs=six(t)[:2]
    xs=ys[1:];hs=gs[1:]
    lap=der(hull(xs))
    iw=[1/(nz(g)*nz(pe(lap,i)))for i,g in zip(xs,hs)]
    p=pstar(a,b)
    res=[[p[m+1]*sum(w*x**(m+1+j)for w,x in zip(iw,xs))for m in range(5)]for j in range(2)]
    for q in res:nz(q[4])
    M=arb_mat([[Z]*j+q+[Z]*(3-j)for q in res for j in range(4)])
    d=nz(M.det())
    return res,d,(xs,hs,p)
pairs=[]
for ((ll,rr),mult)in W["ints"]:
    assert mult==1
    ss=W["B"](ll).union(W["B"](rr));q=W["P"](W["di"])(ss).sqrt()
    a0,b0=(ss-q)/2,(ss+q)/2
    pairs.append((a0,b0))
bounds=[("-3.503e8","-3.502e8"),("-8.734e9","-8.732e9"),
        ("-1.257e9","-1.256e9"),("-3.550e10","-3.549e10")]
r=[early_pair(t,a0,b0)[1]for t in (t6,exact("39/5"))for a0,b0 in pairs]
for u,(l,h) in zip(r,bounds):assert B(l)<u<B(h)
print("Four live quartic resultants exclude simultaneous early top coefficients zero for every nonzero scale of these fixed first-six banks.")
res,d,payload=early_pair(t6,*pairs[0])
xs,hs,P=payload
R0=fit([P(eta*x)/g for x,g in zip(xs,hs)],xs)
py=[I,o["s"],o["q"]]
q0,rem0=pd(pp(py,R0),hull(xs))
eq(q0[1]-o["q"]*R0[4])
eq(q0[0]-o["s"]*R0[4]-o["q"]*(R0[3]+sum(xs)*R0[4]))
for j in range(5):eq(G[j]*eta**j-rem0[j])
eq(R0[4]-eta*pe(res[0],eta))
eq(R0[3]+sum(xs)*R0[4]-eta*pe(res[1],eta))
print("Exact early five-point paired quotient agrees at the literal certified positive eight.")
