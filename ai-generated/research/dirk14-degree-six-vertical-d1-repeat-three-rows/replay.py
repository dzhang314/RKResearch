"""Affine real cubic attachment and three original nonalias reverse rows."""
from fractions import Fraction as F
from pathlib import Path
import sys

base=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(base/"dirk14-degree-six-reversible-quadratic-old-root"))
from gate import add, division, divided_integral, dot, ev, hull, moment, mul, scale, solve
from root import I,O,Q,out

B,Q2,C=out["B"],out["Q"],out["C"]
y0,x0=F(-23,100),F(101,200)
y,x=Q(y0),Q(x0)
fixed=[y,x]+list(map(Q,("-.36",".59",".83","1.12")))
B6=mul(B,hull(fixed))
hy0=y0*y0*(y0-3*x0)/6
hx0=x0*x0*(x0-3*y0)/6


def gap(om):
    return division(add(mul(om,C),scale(divided_integral(om,[I]),-1)),Q2)[1]


mod=[gap([O]*j+B6) for j in range(4)]
mat,rhs=[],[]
for i,(t,amp) in enumerate(zip(fixed[:2],map(Q,(hy0,hx0)))):
    p=mul(B,hull(fixed[:i]+fixed[i+1:]))
    mat.append([moment(p,j) for j in range(3)]+[-ev(Q2,t)/amp])
    rhs.append(-moment(p,3))
for j in range(2):
    mat.append([q[j] for q in mod[:3]]+[O])
    rhs.append(-mod[3][j])
sol,pivs=solve(mat,rhs,lambda z:0 not in z)
assert all(abs(p)>Q("1e-10") for p in pivs)
P,lam=sol[:3]+[I],sol[3]
assert Q("3.90e-5")<lam<Q("3.91e-5")
roots=[]
for lo,hi in (("-1.204174126115","-1.204174126114"),
              (".212546855207",".212546855208"),
              (".314158081425",".314158081426")):
    a,b=map(Q,(lo,hi))
    assert ev(P,a)*ev(P,b)<O
    roots.append(a.union(b))
sites=out["sites"]+fixed+roots
assert len(sites)==14
assert all(abs(t-u)>Q(".084") for i,t in enumerate(sites) for u in sites[:i])
assert all(abs(ev(Q2,t))>Q(".034") for t in sites)
om=mul(B6,P)
der=[j*v for j,v in enumerate(om) if j]
numer=[moment(division(om,[-t,I])[0]) for t in sites]
w=[m/ev(der,t) for m,t in zip(numer,sites)]
assert all(Q("6e-10")<abs(v)<Q(".49") for v in w)
assert abs(w[5]/2)>Q("3e-10")  # both live physical repeat weights
assert 0 in Q(hy0)*numer[5]-lam*ev(Q2,y)
assert 0 in Q(hx0)*numer[6]-lam*ev(Q2,x)
print("Four live affine pivots and three real simple roots; all fourteen scalar weights, including both physical repeat shares, are live.")

# The normalized three-row low reads themselves are rational and exact.
y,x=y0,x0
c=[y,x,y]
g=[y*y/2,F(0),-y*y/2]
h=[2*y**3/3,hx0,2*y**3/3+(x+y)*(g[2]-g[0])]
assert (h[0]+h[2])/2==hy0 and h[0]!=h[2] and g[0]!=g[2]
tap=x*x/(2*(x-y))
r=tap*g[0]/h[1]
s=y-r*h[0]/g[0]
beta=(g[2]-g[0])/(x-y)
eta=(s*g[2]+r*h[2]-g[2]*(y-beta))/(g[0]-g[2])
A=[[y,F(0),F(0)],[tap,x-tap,F(0)],[eta,beta,y-beta-eta]]
assert all(A[i][i]!=0 for i in range(3))
assert all(x!=0 for x in g[::2]+h)
assert [dot(row,g) for row in A]==[s*v+r*u for v,u in zip(g,h)]
for j in range(3):
    data=[t**j for t in c]
    want=[t**(j+1)/F(j+1)+([F(0)]*3,g,h)[j][i] for i,t in enumerate(c)]
    assert [dot(row,data) for row in A]==want

phi=[[g[i],h[i],h[i]*c[i]] for i in range(3)]
def read(data):
    rhs=[dot(row,data) for row in A]
    coeff,_=solve(phi,rhs,lambda u:u!=0)
    assert [dot(row,coeff) for row in phi]==rhs


for j in (3,4,5):
    data=[t**j for t in c]
    rhs=[dot(row,data)-t**(j+1)/F(j+1) for row,t in zip(A,c)]
    coeff,_=solve(phi,rhs,lambda u:u!=0)
    assert [dot(row,coeff) for row in phi]==rhs
for j in range(3):
    read([u*t**j for u,t in zip(h,c)])
assert g[0]+g[2]==0 and all(t!=0 for t in h)
print("All 30 original rational low reads pass on first copy, exterior, and return. Same-clock g and h both differ, with a genuine intervening tap.")
