from hashlib import sha256
from pathlib import Path
from sys import argv

root=Path(argv[1]) if len(argv)>1 else Path(__file__).resolve().parents[1]
dep=root/"dirk14-three-copy-nonflat-late-original-seventh-cap"
manifest=(dep/"SHA256SUMS").read_bytes()
assert sha256(manifest).hexdigest()=="9216be89c8d1f1897a0759ec47a8f902255fd1a87f45f6762f3edc0d2e96b95b"
for line in manifest.decode().splitlines():
    h,n=line.split()
    assert sha256((dep/n).read_bytes()).hexdigest()==h
src=dep/"replay.py"
exec(compile(src.read_text(), str(src), "exec"))

# Two primitive moments, and the independent erased-recipient branch.
for j in (0,1):
    eq(J(Y**j * Y*(1-Y)*e).subs(Y,1),0)
H=S.Matrix(2,2,lambda i,j:J(Y**(i+j+1)*(1-Y)).subs(Y,1))
assert H[0,0]>0 and H.det()>0
eq(C*J(F5)-alpha*Y**3*(Y-1)**2*P,
   F5*Y*(Y-1)*(12*ell-Y)/2)
eq(C,12*(2*Y-1)*ell+Y*(6-7*Y))
eq(C.subs(l,Y/12-m*Y),5*Y*(1-Y))
print("The raw same-clock Jacobi moments and the original erased-receiver C=P obstruction replay exactly.")
