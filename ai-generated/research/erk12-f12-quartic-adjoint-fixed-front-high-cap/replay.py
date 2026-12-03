"""Original size-eight high source and both uneliminated affine quotient defects."""
from hashlib import sha256
from pathlib import Path
import os,sys

repo=Path(os.getenv("RK_RESEARCH_DIR","/tmp/rk-moving/ai-generated/research"))
name="erk12-f12-quartic-adjoint-moving-nineteen-ten"
source=repo/name
if not source.is_dir():source=Path(__file__).resolve().parent.parent/name
idx=(source/"MANIFEST.sha256").read_bytes()
assert sha256(idx).hexdigest()=="cfb0e21f15496b9602865804a5fe42f4a8906aaf53e175cfaedac6197908e7d3"
for s in idx.decode().splitlines():
    h,f=s.split()
    assert sha256((source/f).read_bytes()).hexdigest()==h
sys.path.insert(0,str(source))
from move_front import geom,O,Z,val,mul,add,sc,poly,I,nz,zr,dv,dot
from rooted import graft,multi,phi_stage,phi_vec,key,size,density

F=geom()
K=F["K6"];J5=F["J5"];Q4=F["Q4"];qt=F["qr"];T=F["T"]
tau=J5[-2]-Q4[-2]
W=add(J5,sc(mul([tau,O],Q4),-O))
for v in W[4:]:zr(v)
W=W[:4]
w=mul(T,W)
D,rr=dv([I(w,O)]+[-v/(i+1)for i,v in enumerate(w)],O)
zr(rr);nz(W[-1])
v=[val(D,c)/nz(val(W,c))for c in qt]
a=(v[1]-v[0])/nz(qt[1]-qt[0])
D2=nz(v[2]-v[0]-a*(qt[2]-qt[0]))
D3=nz(v[3]-v[0]-a*(qt[3]-qt[0]))
print("all four literal Q4-root denominators W(q) nonzero, compared on actual W and reverse primitive")
print("two independently uneliminated affine defects",D2.str(22),D3.str(22))
for i in range(4):assert I(mul(poly([O]*(i+1),O),F["L"][2]),O)*((-1)**(i+1))>0
for label,gen,rec in (("leaf-graft",graft,phi_stage),("multisets",multi,phi_vec)):
    trees={key(t):t for t in gen(7)[7]}
    t,u=[trees[x]for x in ("[[][][][][][]]","[[[][][][]][]]")]
    assert all(size(v)<=5 for z in (t,u)for v in z)
    E=rec(F["A"]);a,b=E(t),E(u)
    lam=density(t)//7;mu=density(u)//7
    assert lam>0 and mu>0
    diff=[lam*p-mu*q for p,q in zip(a,b,strict=True)]
    for j in F["phys"]:zr(diff[j])
    chi=nz(dot(F["Q"][-1],diff))
    print(label,"actual high contrast from two normalized original safe size-seven trees",chi.str(24))
