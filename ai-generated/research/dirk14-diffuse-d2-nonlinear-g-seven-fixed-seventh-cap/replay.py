#!/usr/bin/env python3
from contextlib import redirect_stdout
from fractions import Fraction as F
from hashlib import sha256
from io import StringIO
from pathlib import Path
import runpy
R=Path(__file__).resolve().parents[1]
D=R/"dirk14-diffuse-d2-nonlinear-g-seven-scalar-six"
p=D/"SHA256SUMS"
assert sha256(p.read_bytes()).hexdigest()=="297a957164d7b764e31a8cc8c40e48a9470c424cfe670f79682a9b1d367b7b8d"
for l in p.read_text().splitlines():
    h,f=l.split(maxsplit=1);assert sha256((D/f).read_bytes()).hexdigest()==h
with redirect_stdout(StringIO()) as a: U=runpy.run_path(str(D/"replay.py"))
assert a.getvalue()==(D/"expected.txt").read_text()
B,I,Z,Y,nz,hull,div,T,g,H,S,Q,ys,root=(U[x]for x in
    ("B","I","Z","Y","nz","hull","div","T","g","H","S0","R2","ys","root"))
F6=hull(ys)
C=lambda p:sum([T[j]*p[j]for j in range(6)],Y*0)
qr=[div(Y**j*g,F6)for j in range(3)]
rr=[g*V-C(r)for (q,r),V in zip(qr,(H,S,Q))]
ks=[]
for k in (1,2):
    K,rem=div(qr[0][0]*rr[k]-qr[k][0]*rr[0],F6)
    assert K.degree()==6+k;nz(K[6+k])
    assert all(0 in v and abs(v)<B("1e-30")for v in rem.coeffs())
    ks.append(K)
box=[("-1.739","-1.736"),("-.359","-.357"),(".151",".154"),(".569",".572"),
     ("1.885","1.888"),("2.219","2.222"),("2.523","2.526")]
roots=[root(ks[0],l,r,F("1e-33"))for l,r in box]
assert len(roots)==7
assert all(y-x>B(".25")for x,y in zip(roots,roots[1:]))
sn=U["U"]["sn"]
signs=[sn(ks[1](t))for t in roots]
assert signs==[-1,1,1,1,1,1,-1]
assert all(abs(ks[1](t))>B(".008")for t in roots)
print("All seven distinct real roots of the degree-seven first divided compatibility gate: strictly isolated and simple.")
print("Second original divided gate sign on those roots: - + + + + + -, absolute gap > .008.")
print("No separated seventh preserving the true scalar and all three marked actions of this fixed six; pivots never divided.")
