from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
import hashlib,os
root=Path(__file__).resolve().parent.parent
name="dirk14-degree-nine-five-proper-full-original-profile-inlet";d=root/name
if not d.exists():d=Path(os.environ["RK_RESEARCH_DIR"])/name
manifest=(d/"SHA256SUMS").read_bytes()
assert hashlib.sha256(manifest).hexdigest()=="61f554aa5cb70caa5f7fb48ea787a53c4b768e10e3630fc27524980f5c8fee7b"
for ln in manifest.decode().splitlines():
 h,key=ln.split();assert hashlib.sha256((d/key).read_bytes()).hexdigest()==h
spec=spec_from_file_location("inlet",d/"replay.py");g=module_from_spec(spec);spec.loader.exec_module(g)
A,M,X,O,Z=g.A,g.M,g.X,g.O,g.Z
x=[g.scale*t for t in g.c];rough=[1,2,3,4,6,7,8]
sels=[(7,28,0),(4,2,0),(7,28,2),(5,5,0),(6,11,1),(7,39,2),(7,28,1)]
rows=[]
for n,k,j in sels:
 assert n<=7 and n+j<=9
 v=[g.scale**(n-1)*f*t**j for f,t in zip(g.defects[n][k],x)]
 for i in g.mj:g.close(v[i])
 rows.append([v[i]for i in rough])
mt=M(rows);det=mt.det();assert A("2.92e-23")<det<A("2.93e-23")
aa,bb=[A(t).mid()+A(0,A("1e-68"))for t in g.geom.CEN[5:]];om=aa+bb*(1-X);B=X
for t in g.clocks:B*=X-t
for p,q in ((B,B*om*(1/(1-bb))),(B*om,B*om**2*(1/(1-2*bb)))):
 co=g.sole(mt.transpose(),[p(x[i])for i in rough])
 for k,i in enumerate(rough):g.close(p(x[i])-g.dot(co,[r[k]for r in rows]))
 for i in g.mj:g.close(p(x[i]));g.close(q(x[i]))
 U=p.integral()-q
 for j in range(1,5):g.close((U*(1-X)**j).integral()(O))
g.nz(bb);g.nz(1-bb);g.nz(1-2*bb);g.close(om(g.clocks[-1]))
print("Seven clock-padded genuine low defects span all seven old rough coordinates at grade nine; physical determinant in (2.92e-23,2.93e-23).")
print("Two original grade-at-most-nine combinations vanish identically on all fourteen old coordinates; models B and B*omega on distinct live new sites.")
print("Their two unary model quotients are omega/(1-b) and omega^2/(1-2b); V10 moment/anchor replays pass. Their only compatible first diagonal lies at an already used abscissa.")
print("No six-stage completion with six distinct nonzero new weights off the seven old measured clocks and zero old unmeasured weights. Stronger than fixing the terminal clock in advance, not a width-20 exclusion.")
