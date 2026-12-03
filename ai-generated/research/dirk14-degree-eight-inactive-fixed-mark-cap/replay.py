from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
from runpy import run_path

p=Path(__file__).resolve().parents[1]/"dirk14-degree-eight-inactive-old-move"/"replay.py"
assert sha256(p.read_bytes()).hexdigest()=="c0cc228dd56befd80f7f9192f2afe3c985086318b9b9131da97f353952e67b20"
out=StringIO()
with redirect_stdout(out):m=run_path(str(p))
assert out.getvalue()==p.with_name("expected.txt").read_text()
bb,nz,ev,solve,dot,O,J5,P6,a,s,z,e=m["bb"],m["nz"],m["ev"],m["solve"],m["dot"],m["O"],m["J5"],m["P6"],m["a"],m["s"],m["z"],m["e"]
ranges=[
    (("-1.946e-8","-1.945e-8"),("-6.316e-8","-6.315e-8"),("3.617e-6","3.618e-6"),("-9.649e-8","-9.647e-8")),
    (("-5.317e-8","-5.316e-8"),("-1.727e-7","-1.726e-7"),("3.606e-6","3.607e-6"),("-1.008e-7","-1.007e-7")),
]
for B,intervals in zip(m["BANKS"],ranges,strict=True):
    C,AA,dv,rv,xq=[B[k]for k in ("C","AA","dv","rv","xq")]
    out=[]
    for y in ([x*v for x,v in zip(C,dv,strict=True)],rv):
        w=[dot(L,y)for L in AA]
        c0=w[7]/nz((a-O)*ev(J5,a))
        c1,c2=solve([[P6(t),t*P6(t)]for t in (s,z)],[w[i]-(t-O)*c0*ev(J5,t)for i,t in ((9,s),(10,z))])
        f=lambda t:(t-O)*c0*ev(J5,t)+(c1+c2*t)*P6(t)
        out.extend((f(xq)-w[11],f(e)-w[12]))
    for value,(L,H) in zip(out,intervals,strict=True):assert bb(L)<value<bb(H)
    print(f"Seed {B['tag']}: strict independent original A(cd) and A(rho6) mismatches at q; append mismatches also checked separately.")
