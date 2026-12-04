from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
import hashlib,os
name="dirk14-degree-nine-five-proper-full-original-profile-inlet";d=Path(__file__).resolve().parent.parent/name
if not d.exists():d=Path(os.environ["RK_RESEARCH_DIR"])/name
manifest=(d/"SHA256SUMS").read_bytes();assert hashlib.sha256(manifest).hexdigest()=="61f554aa5cb70caa5f7fb48ea787a53c4b768e10e3630fc27524980f5c8fee7b"
for ln in manifest.decode().splitlines():
 h,key=ln.split();assert hashlib.sha256((d/key).read_bytes()).hexdigest()==h
sp=spec_from_file_location("physical",d/"replay.py");g=module_from_spec(sp);sp.loader.exec_module(g)
A,M,X,O,Z=g.A,g.M,g.X,g.O,g.Z
xy=[g.scale*x for x in g.c];mat=[[g.scale*a for a in row]for row in g.A0]
h=[g.dot(row,[x**2 for x in xy])-x**3/3 for row,x in zip(mat,xy)];f=[g.dot(row,h)for row in mat]
for i in range(14):
 if i not in (1,3):g.close(h[i])
g.close(h[1]+h[3]);assert h[1]>A(".0027");g.close(xy[1]-xy[3])
for i in g.mj:g.close(f[i])
raw=[2,4,6,7,8];xr=[xy[i]for i in raw];ar=[f[i]for i in raw]
for i,v in enumerate(xr):
 for t in xr[:i]:g.nz(t-v)
 g.nz(ar[i])
S=M([[v**j for j in range(5)]for v in xr]);g.nz(S.det())
p=g.P(g.sole(S,ar));B=X
for t in g.clocks:B*=X-t
v=(B*p).integral()(O);assert A("1.6600e-6")<v<A("1.6602e-6")
print("Fourth primitive discrepancy is confined to a single repeated old abscissa with opposite nonzero component values.")
print("Ah is nonzero at each of the five remaining old rough rows, whose abscissae are distinct.")
print("The quartic interpolant times the seven-measured-site hull has exact integral in (1.6600e-6,1.6602e-6), not zero.")
print("Pairwise distinct new abscissae off the old rough clocks force all seven rough weights to vanish; old measured collisions need not be excluded for this implication.")
