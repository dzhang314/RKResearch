from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
import hashlib,os
base=Path(__file__).resolve().parent.parent
def pinned(name,digest):
 d=base/name
 if not d.exists():d=Path(os.environ["RK_RESEARCH_DIR"])/name
 data=(d/"SHA256SUMS").read_bytes()
 assert hashlib.sha256(data).hexdigest()==digest
 for line in data.decode().splitlines():
  h,k=line.split();assert hashlib.sha256((d/k).read_bytes()).hexdigest()==h
 return d
d=pinned("dirk14-degree-nine-five-proper-full-original-profile-inlet","61f554aa5cb70caa5f7fb48ea787a53c4b768e10e3630fc27524980f5c8fee7b")
pinned("dirk14-five-proper-inlet-all-old-rough-weights-forced-off","2e0e4c5f1331c6af7241eaf2d16e2abb2b9fc266a4a0a6d8536cf3ab487e3aec")
pinned("dirk14-five-proper-inlet-thirteen-distinct-output-obstruction","3cf8f9a85cae9777c5f2a52fdee887d3bbf89a3efcc1c56af10ede77eb66b38b")
sp=spec_from_file_location("inlet",d/"replay.py");g=module_from_spec(sp);sp.loader.exec_module(g)
A,M,X,Z,O=g.A,g.M,g.X,g.Z,g.O
rough=[1,2,3,4,6,7,8]
cols=[(8,67),(5,5),(4,2),(8,28),(6,11),(8,95),(8,106),(8,39)]
rows=[]
for n,i in cols:
 f=g.defects[n][i]
 rows.append([g.scale**(n-1)*(f[k]-f[5]*g.Jp(g.c[k]))for k in rough]+[g.scale**(n-1)*f[5]])
det=M(rows).det();assert A("2.1248e-26")<det<A("2.1249e-26")
j=X*g.P([1,-27,225,-825,1485,-1287,429]);norm=g.nz(j(g.scale))
phi=j*(1/norm)
for i,x in enumerate(g.c):g.close(g.Jp(x)-phi(g.scale*x))
g.close(j.integral()(O)-O/56)
for k in range(1,7):g.close((j*(1-X)**k).integral()(O))
B=X
for t in g.clocks:B*=X-t
bp=B*(X-1)
mu=[(bp*X**i).integral()(O)for i in range(6)]
mat=M([mu[k:k+3]for k in range(3)]);det=mat.det();assert A("1.6797e-20")<det<A("1.6798e-20")
p,q,r=g.sole(mat,[-v for v in mu[3:]])
disc=r*r*q*q-4*q**3-4*r**3*p-27*p*p+18*r*q*p
assert A("-1.2571e-5")<disc<A("-1.2570e-5")
print("The true eighth Jacobi discrepancy has mass 1/56 and zero first through sixth (1-x)-moments.")
print("The augmented seven-rough-plus-eighth-mass original-profile minor has determinant in (2.1248e-26,2.1249e-26), up to the stated nonzero mass normalization.")
print("The eleven-site cubic moment matrix has determinant in (1.6797e-20,1.6798e-20); the unique monic cubic has discriminant in (-1.2571e-5,-1.2570e-5).")
print("No real six-row completion with six new pairwise distinct abscissae off all old abscissae, independently of the twenty output weights. A changed inlet or a genuine abscissa collision is not excluded.")
