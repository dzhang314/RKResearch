"""Original joint canonical eleven-variable exact isolated root."""
from pathlib import Path
import json
from flint import arb,ctx
from uz_ad11 import aQ,dQ,D
from uz_release import canonical,ar,Cpol
ctx.prec=825
P=json.loads((Path(__file__).resolve().parent/"uz_full_center.json").read_text())
x=list(map(aQ,P["center"]))
V=[list(map(aQ,r))for r in P["pre"]]
eps=aQ("1e-105")
X=[D(arb(z,eps),tuple(aQ(i==j)for i in range(11)))for j,z in enumerate(x)]
FC,_=canonical(*map(D,x),F=dQ)
Fx,h=canonical(*X,F=dQ)
k=lambda x:x.x
assert all(abs(sum(p*q.x for p,q in zip(r,FC)))<aQ("1e-167")for r in V)
for i,r in enumerate(V):
    dr=sum(abs(aQ(i==j)-sum(p*q.d[j]for p,q in zip(r,Fx)))for j in range(11))
    assert dr<aQ("1e-40")
assert all(0 in q.x for q in Fx)
p,r,v,u,t,vt,A,B,C,s,bF=map(k,X)
aF=(24-45*bF+20*bF*bF)/(30*(1-bF)**2)
assert all(0 not in v for v in (bF,1-bF,aF,aF-bF))
assert all(0 not in d.x for d in [*h['piv'],*h['pivS'],*h['g'],h["star"][0],*h['sig'][5:8],h['E0'],h['fs0'],h['Bu'],h['H1'][1],h['rat']])
assert all(abs(q.x)<aQ("1e-70")and 0 in q.x for q in h['rs'])
Y=list(map(k,h['Y']))
assert all(abs(y-z)>aQ(".0345")for i,y in enumerate(Y)for z in Y[:i])
xi=p*k(h['root'])
assert all(abs(xi-y)>aQ(".011")for y in Y)
_,_,nd,ev,_,J,_=ar(aQ)
lambda0=[]
for i,y in enumerate(Y):
    N=nd(x for j,x in enumerate(Y)if i!=j)
    lambda0.append(J(N)/ev(N,y))
assert all(abs(v)>aQ("1.34e-5")for v in lambda0)
assert any(v>0 for v in lambda0)and any(v<0 for v in lambda0)
print("exact 11D original joint root: displacement <1e-167; contraction <1e-40")
print("actual off-u ξ and full distinct clock/mass guards; minimum gap>.0345, |mass|>1.34e-5")
print("x, r, v, s, F8 contact:",*(a.str(15,radius=False)for a in [p,r,v,s,bF]))
