#!/usr/bin/env python3
"""Outward scalar hull and actual four reverse rows for the moving live repeat."""
import importlib.util
from hashlib import sha256
from four_identities import verify
import sys
from pathlib import Path
from fractions import Fraction as F
from math import prod
base=Path(__file__).resolve().parent.parent/"dirk14-degree-seven-c2-two-anchor-late-repeat-three"
assert sha256((base/"SHA256SUMS").read_bytes()).hexdigest()=="afbc05dd234a5912f3dbe587539e2a3e1134edf09fcef58a6be0361df55f851f"
sys.path.insert(0,str(base))
spec=importlib.util.spec_from_file_location("old_repeat",base/"replay.py")
old=importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)
sys.path.pop(0)
A,AD,arb,live=old.A,old.AD,old.arb,old.live
polypro,polyval,sm,det=old.polypro,old.polyval,old.sm,old.det
# Tighten the uniquely certified p/y box and the same final-old sign branch.
pre=old.src
contract=pre.contraction
pre.contraction=lambda cs,ra:contract(cs,A("1e-47"))
qold=pre.rootbase()
C0=qold["contact"]
olo,ohi=F(19,50),F(39,100)
sl,sr=old.sgn(C0(A(olo))[0]),old.sgn(C0(A(ohi))[0])
assert sl*sr==-1
for _ in range(115):
    v=(olo+ohi)/2; k=old.sgn(C0(A(v))[0]); assert k
    if k==sl:olo=v
    else:ohi=v
x12=arb(A((olo+ohi)/2),A((ohi-olo)/2))
assert live(C0(x12)[1])
xold=[A(0),A(1),1-qold["p"],1-qold["y"],1-x12]
assert all(live(x-y)for i,x in enumerate(xold)for y in xold[i+1:])
B=[A(1)]
for x in xold:B=polypro(B,[-x,A(1)])
LB=[old.ini(B,j)for j in range(10)]
r,z,g,h=F(1,2),F(6,7),F(360,343),F(1)
tau=A(F(1,154594440))

def bb(C,k):
    return sm(c*LB[i+k] for i,c in enumerate(C))
def mat(t):
    ad=isinstance(t,AD)
    o=AD(1)if ad else A(1)
    P,Q,S=[[-t*A(v),o]for v in (r,F(1),z)]
    C=polypro(polypro(P,Q),S)
    L0=polypro(P,S);L1=polypro(Q,S);L2=polypro(P,Q)
    M=[[bb(C,i+j)for j in range(5)]for i in range(3)]+[
       [bb(L0,j)*A(1-3*r)-bb(L1,j)*A(r*r*(r-3))for j in range(5)],
       [bb(L2,j)*A(g)-bb(L0,j)*A(h)for j in range(5)]]
    M[2][4]+=tau
    return M
def cert():
    lo,hi=F(327,1000),F(329,1000)
    fl=old.sgn(det(mat(A(lo)))); fr=old.sgn(det(mat(A(hi))))
    assert fl*fr==-1
    for _ in range(54):
        m=(lo+hi)/2
        v=old.sgn(det(mat(A(m))))
        if v==0:break
        if v==fl:lo=m
        else:hi=m
    t=arb(A((lo+hi)/2),A((hi-lo)/2))
    assert live(det(mat(AD(t,1)),True).d)
    piv=(0,2,3,4)
    M=mat(t)
    C=[M[i][:4]for i in piv]
    d=det(C); assert live(d)
    u=[-M[i][4]for i in piv]
    f=[det([[u[i]if j==k else C[i][j]for j in range(4)]for i in range(4)])/d for k in range(4)]+[A(1)]
    xx=[]
    for lo,hi in [(F(66,1000),F(69,1000)),(F(434,1000),F(438,1000)),
                  (F(796,1000),F(800,1000)),(F(935,1000),F(938,1000))]:
        sa,sb=old.sgn(polyval(f,A(lo))),old.sgn(polyval(f,A(hi)))
        assert sa*sb==-1
        for _ in range(33):
            v=(lo+hi)/2; vv=old.sgn(polyval(f,A(v)))
            if vv==0:break
            if sa==vv:lo=v
            else:hi=v
        xx.append(arb(A((lo+hi)/2),A((hi-lo)/2)))
    s,x=t*A(r),t*A(z)
    roots=[s,t,x]+xx
    allx=xold+roots
    assert all(live(a-b)for i,a in enumerate(allx)for b in allx[i+1:])
    def Cj(j):
        a=[A(1)]
        for k,v in enumerate(roots):
            if j!=k:a=polypro(a,[-v,A(1)])
        return a
    den=[polyval(B,v)*prod((v-u for k,u in enumerate(roots)if k!=j),start=A(1))
         for j,v in enumerate(roots)]
    MM=[bb(Cj(j),0)for j in range(7)]
    assert all(live(v) for v in den+MM)
    w=[a/b for a,b in zip(MM,den)]
    assert w[0]<0 and w[1]>0 and w[2]<0 and all(v>0 for v in w[3:])
    a=A(1);b=w[0]-a; assert b<0
    ht=t*A(h)
    hx=t*A(g)
    hs=A(F(5,4))*t*w[0]/b
    rt=-t*w[0]/(4*b)
    row3=[t-rt,rt,-t/2]
    ob=b/w[0]*(-A(F(24,343))*t)
    row4=[A(F(48,49))*t-ob,-A(F(6,49))*t,ob,A(0)]
    assert all(live(c)for c in [s, ht,hs,hx]+row3+row4[:3])
    assert row3[1]<0 and row4[2]<0
    print("forced-fourth moving scalar determinant has an isolated live root, 327/1000<t<329/1000")
    print("all four remaining scalar sites isolated, all seven true scalar weights live")
    print("repeat pair physically split and individually live, actual nonzero pooled weight")
    print("four literal reverse rows at (s,t,s,x), two exact zero diagonals allowed; true scalar/mark gates paid")
    return locals()
if __name__=="__main__":
    verify()
    cert()
