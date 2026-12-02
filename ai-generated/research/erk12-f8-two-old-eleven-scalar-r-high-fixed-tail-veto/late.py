"""Exact original late mixed-shape ranks at the isolated r/highest root."""
from itertools import permutations
from hashlib import sha256
from math import prod
from pathlib import Path
import os,sys
from flint import arb_mat
b=Path(os.environ.get("RK_R_HIGH_ROOT",str(Path(__file__).resolve().parent.parent/"erk12-f8-two-old-eleven-scalar-r-high-root")))
assert sha256((b/"MANIFEST.sha256").read_bytes()).hexdigest()=="2fcc03f891b5688b0fa16039a9cb7794a37758658c18e6d6d6b50a401415406f"
for q in (b/"MANIFEST.sha256").read_text().splitlines():
    h,n=q.split()
    assert sha256((b/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(b))
import physical
from physical import solve
from verify import yf,gys,ms,AZ,A1,aQ,xi,ev,nd,o,z,J
ix=[0,1,2,3,4,5,8,9,10]
Y=[yf[i]for i in ix]
G=[gys[i]for i in ix]
M=[ms[i]for i in ix]
R=[o/g for g in G]
Qd=[prod(y-x for j,x in enumerate(Y)if j!=i)for i,y in enumerate(Y)]
Hs=[[sum(y**(i+j)*g/(y*d)for y,g,d in zip(Y,R,Qd))for j in range(4)]for i in range(4)]
assert 0 not in arb_mat(Hs).det()
def dual(q):
    W=solve(Hs,[q**i for i in range(4)])
    w=[ev(W,y)/(y*d)for y,d in zip(Y,Qd)]
    assert all(0 in sum(q*y**j for q,y in zip(w,Y))for j in range(1,6))
    assert all(0 in sum(v*r*y**j for v,r,y in zip(w,R,Y))-q**j for j in range(4))
    return w
w1,wz=dual(o),dual(xi)
Ws=[(AZ/A1*v-u)/q for v,u,q in zip(w1,wz,M)]
assert all(0 not in x for x in Ws[5:])
print("actual mixed normalization, all four possible last physical ratios are live")
X=[1-y for y in Y]
def g(x):
    return 132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
def QH(x):
    return [x**(k+3)/(k+3)-x**(k+2)/(k+2)+x*g(x)/((k+2)*(k+3))for k in range(4)]
def sign(v):
    assert 0 not in v
    return "+" if v>0 else "-"
allS=[]
for i,j,l in permutations(range(5,9),3):
    def pair(a):
        t=[v-Ws[a]/Ws[l]*u for v,u in zip(QH(X[a]),QH(X[l]))]
        return [t[k+2]-(X[j]+X[l])*t[k+1]+X[j]*X[l]*t[k]for k in range(2)]
    u,v=pair(j),pair(i)
    det=u[0]*v[1]-u[1]*v[0]
    allS.append(sign(det))
assert "".join(allS)=="-+-+-+"+"-+----"+"++---+"+"+--+-+"
for i in range(4):
    print("physical third-of-last tag",i+5,"determinants","".join(allS[6*i:6*i+6]))
print("all 24 original contact-free last-three ranks fail on this fixed exact mesh")
