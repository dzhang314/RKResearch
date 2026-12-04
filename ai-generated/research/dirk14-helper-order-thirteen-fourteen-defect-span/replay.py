from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
import hashlib,os
name="dirk14-twenty-slot-zero-weight-helper-original-order-thirteen"
d=Path(__file__).resolve().parent.parent/name
if not d.exists():d=Path(os.environ["RK_RESEARCH_DIR"])/name
manifest=(d/"SHA256SUMS").read_bytes()
assert hashlib.sha256(manifest).hexdigest()=="fe3814fee4ee3ca2830a163deb98a2bb6bf52e8a42b6d47a7b378c725028c812"
for ln in manifest.decode().splitlines():
 h,key=ln.split();assert hashlib.sha256((d/key).read_bytes()).hexdigest()==h
sp=spec_from_file_location("tableau13",d/"replay.py");g=module_from_spec(sp);sp.loader.exec_module(g)
A,O,Z=g.A,g.O,g.Z
def dj(j):return [sum((g.bbwt[i]*g.Y[i]**j*g.T[i][k]for i in range(k,6)),Z)-g.bbwt[k]*g.Y[k]**(j+1)/(j+1)for k in range(6)]
def rr(m):
 return [g.dot(row,[v**m for v in g.omx])-o**(m+1)/(1-(m+1)*g.bb)-(g.S[m]if i==5 else Z) for i,(row,o)in enumerate(zip(g.T,g.omx))]
d2,d3=dj(2),dj(3);r1,r2=rr(1),rr(2)
for j in range(3):g.close(g.dot(d2,[v**j for v in g.omx]))
g.close(d2[0]);g.close(d2[-1]);g.close(d2[4]-g.bbwt[4]*g.Y[4]**3/6)
p=[O]
for v in g.omx[1:4]:p=[b-v*a for a,b in zip(p+[Z],[Z]+p)]
q=g.dot(d2,[v**3 for v in g.omx]);g.close(q-d2[4]*sum((h*g.omx[4]**j for j,h in enumerate(p)),Z))
gates=[g.dot(d3,r1),g.dot(d2,[g.dot(r,r1)for r in g.T]),g.dot(d2,r2),g.dot(d3,[v**2 for v in g.omx]),q]
bounds=[('-1.01e-9','-.99e-9'),('-1.77e-10','-1.75e-10'),('-7.24e-11','-7.22e-11'),('1.55e-10','1.57e-10'),('-1.89e-11','-1.87e-11')]
for x,(lo,hi) in zip(gates,bounds):assert A(lo)<x<A(hi)
print("Five remaining sufficient degree-fourteen pairings all separated in the physical order-thirteen fixture.")
print("d2 has a forced nonzero penultimate entry, vanishes on helper and terminal and kills quadratics.")
print("d2(omega^3) in (-1.89,-1.87)e-11, invariant under its free late-stage coefficient; four-node cardinal formula also verified.")
