"""Affine scalar attachment and two literal chronological reverse rows."""
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
                      "dirk14-degree-six-reversible-quadratic-old-root"))

from gate import add, division, divided_integral, ev, hull, moment, mul, scale
from root import I,O,Q,a,out

Q2,B,C=out["Q"],out["B"],out["C"]
head=[Q("-23/100")+i*Q("147/1000") for i in range(9)]
H=hull(head)


def aff(L):
    Om=mul(B,L)
    return division(add(mul(Om,C),scale(divided_integral(Om,[I]),-1)),Q2)[1]


u,v=aff(H),aff([O]+H)
assert abs(u[1])>Q("1e-5")
z=v[1]/u[1]
tau=v[0]-z*u[0]
assert -Q(".389")<z<-Q(".388")
assert -Q("1.70e-5")<tau<-Q("1.69e-5")
new=[z]+head
sites=out["sites"]+new
assert all(abs(t-v)>Q(".053") for i,t in enumerate(sites) for v in sites[:i])
assert all(abs(ev(Q2,t))>Q(".011") for t in sites)
assert all(u<v for u,v in zip(new,new[1:]))
L=hull(new)
om=mul(B,L)
dom=[j*t for j,t in enumerate(om) if j]
M=[moment(division(om,[-t,I])[0])+tau for t in sites]
w=[m/ev(dom,t) for t,m in zip(sites,M)]
assert all(abs(v)>Q("3e-11") for v in w)
assert all(abs(v)<Q(".33") for v in w)
print("Fifteen distinct guarded scalar sites; all cardinal-plus-defect weights individually live and the ten new clocks ordered.")

# Select the common physical cofactor scale from the first self.
x,y=new[:2]
lam=(x*x/2)*M[5]/ev(Q2,x)
assert 0 not in lam
g=[lam*ev(Q2,t)/b for t,b in zip(new,M[5:])]
assert all(0 not in c for c in g)
a0=(y*y/2-g[1])/(y-x)
A2=[[x,O],[a0,y-a0]]
for i,t in enumerate(new[:2]):
    assert 0 in sum(A2[i],O)-t
    assert 0 in sum((v*u for v,u in zip(A2[i],new[:2])),O)-t*t/2-g[i]
    assert 0 not in A2[i][i]

def apply(i, inp):
    return sum((a*b for a,b in zip(A2[i],inp)),O)


def affine_check(out):
    c1=(out[1]-out[0])/(y-x)
    c0=out[0]-x*c1
    assert all(0 in c0+t*c1-v for t,v in zip((x,y),out))


for j in range(2,6):
    data=[t**j for t in (x,y)]
    affine_check([(apply(i,data)-t**(j+1)/(j+1))/g[i]
                  for i,t in enumerate((x,y))])
for j in range(4):
    data=[g[i]*t**j for i,t in enumerate((x,y))]
    affine_check([apply(i,data)/g[i] for i in range(2)])
print("Two literal reverse rows with true zero D0 and live D1; all twenty low scalar and marked reads use their allowed ratios.")
