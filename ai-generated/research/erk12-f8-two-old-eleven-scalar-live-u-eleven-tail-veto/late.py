"""Necessary contact-free terminal gate on the real actual live-u sixth fibre."""
from itertools import permutations
from math import prod

from pathlib import Path
from hashlib import sha256
import os,sys
base=Path(os.environ.get("RK_LIVE_U_ELEVEN",str(Path(__file__).resolve().parent.parent/"erk12-f8-two-old-eleven-scalar-live-u-eleven")))
assert sha256((base/"MANIFEST.sha256").read_bytes()).hexdigest()=='6e5ba33c047a0f92304242c348f178269ae3bb8cc1569f52079916f313f0da46'
for l in (base/"MANIFEST.sha256").read_text().splitlines():
    h,q=l.split()
    assert sha256((base/q).read_bytes()).hexdigest()==h
sys.path.insert(0,str(base))
from uz_move_physical import m,E,p,u,phys,g,Aone,Axi,QA,ev,o,z,solve
Y=phys[:9];co=g[:9]
X=[1-y for y in Y]
xi=p*u;shape=Axi/Aone
Qd=[prod(y-x for j,x in enumerate(Y)if j!=i)for i,y in enumerate(Y)]
A=[[sum(y**(i+j)/(y*d*g)for y,d,g in zip(Y,Qd,co))for j in range(4)]for i in range(4)]
rhs=[shape-xi**i for i in range(4)]
WW=solve(A,rhs)
sig=[ev(WW,y)*(y-1)/g for y,g in zip(Y,co)]
assert all(0 not in x for x in sig[5:8])
def jac(x):return 132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
def QH(x):return [x**(k+3)/(k+3)-x**(k+2)/(k+2)+x*jac(x)/((k+2)*(k+3))for k in range(4)]
Q=list(map(QH,X))
dt=lambda a,b:a[0]*b[1]-a[1]*b[0]
all=[]
for k,j,l in permutations(range(5,8)):
    a,b=X[j],X[l]
    V=lambda i:[Q[i][k+2]-(a+b)*Q[i][k+1]+a*b*Q[i][k]for k in range(2)]
    K,J,L=V(k),V(j),V(l)
    e=dt(J,K)*sig[l]-dt(J,L)*sig[k]-dt(L,K)*sig[j]
    assert 0 not in e
    all.append(1 if e>0 else -1)
    print('true terminal order',k,j,l,e.str(15,radius=False))
print('all six contact-free terminal gates fail at this exact sixth fibre',all)
