"""One actual moment cannot pay both delayed modes on the fixed head."""
from hashlib import sha256
from pathlib import Path
from os import environ
import sys
here=Path(__file__).resolve().parent
name="erk12-f13-true-jacobi-delayed-ten"
base=here.parent/name
if not base.is_dir():base=Path(environ.get("RK_RESEARCH_DIR",here.parent))/name
m=(base/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()=="c71628961103785fbd1bc281edb4a7903f47f3f04eabe6b34ec6a827a1ebb5bd"
for l in m.decode().splitlines():
    h,p=l.split()
    assert sha256((base/p).read_bytes()).hexdigest()==h
sys.path.insert(0,str(base))
from physical import front,mul,ar,nodal,card,I,J5,nz,Z,O,arb_mat

def moments():
    A,D,q,old,mu,az=front()
    K=nodal(old)
    jc=J5(O)
    xi=I(mul([Z,O,-O],mul(jc,jc)),O)
    top=mul(K,[O,-O])
    t=[I([Z]*i+top,O)-(xi if i==4 else Z)for i in range(5)]
    C=arb_mat([[t[i+j]for j in range(3)]for i in range(3)])
    det=nz(C.det())
    req=[]
    for alpha in (2,3):
        pol=[sum(mu[j][alpha]*p[k] for j,p in enumerate([card(old,i) for i in range(7)]))for k in range(7)]
        rhs=[I([Z]*i+mul([O,-O],pol),O)for i in range(4)]
        a=C.solve(arb_mat([[u]for u in rhs[:3]]))
        req.append((rhs[3]-t[3]*a[0,0]-t[4]*a[1,0])/nz(a[2,0]))
        if alpha==2:assert a[2,0] < ar("-34297")
        else:assert a[2,0]>ar("32177")
    diff=req[0]-req[1]
    assert ar("2.81e-9")<diff<ar("2.83e-9")
    assert ar("1.34e-18")<det<ar("1.35e-18")
    print("original delayed profiles, common Hankel determinant",det.str(17))
    print("two necessary values of the same scalar moment",*[v.str(17)for v in req])
    print("outward separation > 2.81e-9, fixed-front all distinct-live offsite meshes in the stated chart")

if __name__=="__main__":moments()
