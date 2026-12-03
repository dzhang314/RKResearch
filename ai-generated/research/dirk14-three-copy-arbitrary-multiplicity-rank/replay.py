from hashlib import sha256
from pathlib import Path
from subprocess import check_output
from sys import argv, executable
import sympy as S

root=Path(argv[1]) if len(argv)>1 else Path(__file__).resolve().parents[1]
for name,digest in [
  ("dirk14-three-copy-actual-grade-eight-rank","0feca6a6f196757cf3f54fb981ffec7de7ec81ed83e4a6b11647350e90dcc957"),
  ("dirk14-three-copy-forced-rank-four-flags","64a74012402be18a360475fbdc6d322d340e520834025cfabdaa74740ed6d0e3"),
  ("dirk14-causal-linear-scalar-compression","2819888cff02bc51ec7846d56473900bc4d26d5ebbfecb8352ce3d15dc2fc8db"),
]:
    dep=root/name
    mf=(dep/"SHA256SUMS").read_bytes()
    assert sha256(mf).hexdigest()==digest
    for line in mf.decode().splitlines():
        h,n=line.split()
        assert sha256((dep/n).read_bytes()).hexdigest()==h
    assert check_output([executable,"-B","replay.py"],cwd=dep)==(dep/"expected.txt").read_bytes()
print("Original grade-eight, rank-growth and causal scalar-compression receipts match their pinned sources.")

xs=[0,2,2,0,2,3,3]
X=S.diag(*xs)
E0=S.Matrix([[1,0,0,0,0],[0,1,0,0,0],[0,0,1,0,0],[1,0,0,0,0],
             [0,2,-1,0,0],[0,0,0,1,0],[0,0,0,0,1]])
F=E0*S.Matrix([[1,1,0,0,0],[0,1,0,1,0],[1,0,1,0,0],[0,1,2,1,0],[0,0,0,1,1]])
idx=[]
for i in range(len(xs)):
    if F[idx+[i],:].rank()>len(idx):idx.append(i)
assert idx==[0,1,2,5,6]
P=S.eye(len(xs))[idx,:]
E=F*(P*F).inv()
assert E==E0 and P*E==S.eye(len(idx))
XX=S.diag(*[xs[i] for i in idx])
assert X*E==E*XX and E*S.ones(len(idx),1)==S.ones(len(xs),1)
assert all(E[j,h]==0 for j in range(len(xs)) for h,i in enumerate(idx) if i>j)
N0=S.Matrix([[1,0,0,0,0],[3,2,0,0,0],[2,-1,5,0,0],[1,3,0,4,0],[1,0,6,7,1]])
K0=S.eye(len(xs))[:,4]*S.Matrix([[-1,0,0,1,0,0,0]])
assert K0!=S.zeros(len(xs)) and K0*E==S.zeros(len(xs),len(idx))
N=E*N0*P+K0
assert N.is_lower and (P*N*E).is_lower
assert N*E==E*N0 and P*N*E==N0

w=S.Matrix([1,-2,4,0,3,-1,S.Rational(3,5)])
ww=E.T*w
assert ww[0]!=0 and ww[1]!=0
for j in range(8):
    assert (w.T*X**j*S.ones(len(xs),1))==(ww.T*XX**j*S.ones(len(idx),1))
for j in range(3):
    D=N.T*X**j*w-X**(j+1)*w/(j+1)
    DD=N0.T*XX**j*ww-XX**(j+1)*ww/(j+1)
    assert E.T*D==DD
print("Repeated retained clocks, signed earlier-coordinate reconstruction, and all three projected primitive identities pass exactly.")
