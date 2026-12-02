"""True size-six primitive profile witnesses; conditional last-two contact test."""
from pathlib import Path
from hashlib import sha256
import os,sys
base=Path(os.environ.get("RK_SHIFTED_ELEVEN",str(Path(__file__).resolve().parent.parent/"erk12-f8-two-old-eleven-scalar-shifted-eleven")))
assert sha256((base/"MANIFEST.sha256").read_bytes()).hexdigest()=="58c2bf81764bab95322434073be19399dd182f531bedd924fe9224a51a1d858e"
for v in (base/"MANIFEST.sha256").read_text().splitlines():
 h,n=v.split()
 assert sha256((base/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(base))
from shifted6_literal import *
from itertools import combinations
# G profile at grade 5, found from four independently reconstructed original errors.
Vf=[v**5 for v in cl]
V=[(u,[x-c*y for x,y in zip(v,Vf)])for u,(v,c) in ord.items()if len(u)==5]
def c0(j):
 return [g[i]*v for i,v in enumerate(pool(V[j][1])[:4])]
ix=next(z for z in combinations(range(32),4)if 0 not in det([c0(j)for j in z]))
k=solve([list(row)for row in zip(*(c0(j)for j in ix))],[y[i]-1 for i in range(4)])
raw=[sum(c*V[j][1][i]for c,j in zip(k,ix))for i in range(14)]
d=[v-y*y/2 for v,y in zip(ord["LY"][0],cl)]
# raw a,p contrast corrections exactly zero on the original older four.
a=cl[1];d1=d[2]
m0,n0=solve([[d[1],a*d[1]],[d1,d1]],[raw[1],raw[2]])
f_psi=[h-(m0+n0*y)*d for h,y,d in zip(raw,cl,d)]
for i in (0,1,2,4):ck(f_psi[i],z)
for i,v in enumerate(pool(f_psi)):ck(g[i]*v,y[i]-1)
ld=[dot(row,d)for row in G]
D0=D*source[0]
b0=(ld[2]/D0-1)/((1-a)*d1)
f_H=[v/D0-b0*(y-a)*d for v,y,d in zip(ld,cl,d)]
for i,w in enumerate(pool(f_H)):ck(w,Hc[i])
src=[ [v**5 for v in cl], [v*(v-1)*h for v,h in zip(cl,f_H)],f_psi ]
Y5=[0,1,2]
raw6=[[dot(row,I)for row in G]for I in src]
pool6=[[w-(y[i]**6/6 if k==0 else z) for i,w in enumerate(pool(w))]for k,w in enumerate(raw6)]
xx=[1-w for w in Xy[:9]]
b0=mass[:9]
print("true grade-five scalar RP3 full; independent original basis",*[V[j][0]for j in ix])
for j,k in combinations((6,7,8),2):
    Q=[[sum(w*(-a*(1-a))*(a-xx[j])*(a-xx[k])*a**d*f
          for w,a,f in zip(b0,xx,K))for d in (0,1)]for K in pool6]
    x=[det([Q[a],Q[b]])for a,b in combinations(range(3),2)]
    print('true last pair',j,k,'contact-free original sixth minors',*(v.str(12,radius=False)for v in x))
    assert any(0 not in v for v in x)
