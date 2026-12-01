"""Outward fourth-contact algebra, on a new exact scalar attachment."""
from pathlib import Path
from runpy import run_path
from types import FunctionType
import sys

base=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(base/"dirk14-degree-six-reversible-quadratic-old-root"))
from gate import add, division, divided_integral, ev, gate, hull, interpolation, moment, mul, scale, solve
import root as r
I,O,Q=r.I,r.O,r.Q


def dot(a,b):
    return sum((x*y for x,y in zip(a,b)),O)


def J(p):
    return [O]+[v/(i+1) for i,v in enumerate(p)]


# Same certified old root; only tighten the already-used contraction box.
rad=Q("1e-70")
box=[(t-rad).union(t+rad) for t in r.center]
F,d=gate(r.D(box[0],(I,O)),r.D(box[1],(O,I)),r.D(r.x),r.is_live)
assert all(abs(dot(row,[v.v for v in r.FF]))<rad/4 for row in r.P)
assert all(sum((abs(Q(int(i==j))-dot(row,[f.g[j] for f in F])) for j in range(2)),O)<I/4
           for i,row in enumerate(r.P))
d={k:([r.num(v) for v in u] if isinstance(u,list) else r.num(u)) for k,u in d.items()}
B,Q2,C=d["B"],d["Q"],d["C"]

# Reuse the immutable third-compatibility formulas at tighter real boxes.
# Create a fresh function with certified input balls, never edit the predecessor.
g3=run_path(str(base/"dirk14-degree-six-reversible-quadratic-three-rows"/"replay.py"))
f3=g3["fixture"]
lo,hi=map(Q,(".02388229050168310256335466126021075",".02388229050168310256335466126021083"))
g3env={**f3.__globals__,"out":d,"B":B,"Q2":Q2,"C":C,"lo":lo,"hi":hi}
fixture=FunctionType(f3.__code__,g3env)
assert fixture(lo)[0]<O<fixture(hi)[0]
res,x0,h0,A,_=fixture(lo.union(hi))
assert 0 in res
print("The same old root and a narrower exact IVT third bracket preserve every original first-three chronological read.")

def scalar_fit(j,n):
    p=[x**j for x in x0]
    v=[(dot(w,p)-t**(j+1)/(j+1))/u for w,t,u in zip(A,x0,h0)]
    return interpolation(x0[:n],v[:n])


def mark_fit(j,n):
    p=[g*t**j for t,g in zip(x0,h0)]
    v=[dot(w,p)/u for w,u in zip(A,h0)]
    return interpolation(x0[:n],v[:n])


T2,T3=scalar_fit(2,2),scalar_fit(3,3)
R0,R1=mark_fit(0,2),mark_fit(1,3)

def T(p):
    def cf(j): return p[j] if j<len(p) else O
    return add(add([cf(1)],scale(T2,cf(2))),scale(T3,cf(3)))


W=hull(x0)
V=interpolation(x0,h0)
F=add(T(V),scale(R0,-1))
k=V[2]*(I/3+F[1])
U=T(W)
R,rem=division(add(J(W),mul(V,U)),W)
assert all(0 in u for u in rem)
E=add(mul(F,R),scale(U,-k))
assert Q(".53")<k<Q(".55") and Q("3.12")<I-F[1]<Q("3.13")
assert abs(F[0])>Q(".05") and abs(Q2[0])>Q(".4")
assert 0 in E[0]  # exact zero from the original two polynomial constants
assert Q(".024")<E[1]<Q(".025") and -Q(".383")<E[2]<-Q(".382")
z=-E[1]/E[2]
assert Q(".06337")<z<Q(".06339")
assert -Q(".221")<ev(F,z)<-Q(".219")
assert 0 not in ev(W,z)
hz=ev(V,z)-k*ev(W,z)/ev(F,z)
assert Q(".018")<hz<Q(".019")
nodes=x0+[z]
heights=h0+[hz]
row=[]
for i,t in enumerate(nodes):
    p=hull(nodes[:i]+nodes[i+1:])
    p=scale(p,I/ev(p,t))
    row.append(ev(J(p),z)+hz*ev(T(p),z))
A=[w+[O] for w in A]+[row]
assert all(abs(A[i][i])>Q(".06") for i in range(3)) and 0 in A[3][3]
print("The regular exact fourth quadratic has only one live separated root; its literal row has exact zero self and both old marked actions.")

# Six affine scalar equations: four signed amplitudes plus two mod-Q coefficients.
fixed=nodes+list(map(Q,(".29",".87")))
Bh=mul(B,hull(fixed))
def gap(Om):
    return division(add(mul(Om,C),scale(divided_integral(Om,[I]),-1)),Q2)[1]

R=[gap([O]*j+Bh) for j in range(5)]
M, rhs=[],[]
for i,(t,g) in enumerate(zip(nodes,heights)):
    p=mul(B,hull(fixed[:i]+fixed[i+1:]))
    M.append([moment(p,j) for j in range(4)]+[I,-ev(Q2,t)/g])
    rhs.append(-moment(p,4))
for j in range(2):
    M.append([v[j] for v in R[:4]]+[-I if j==0 else O,O])
    rhs.append(-R[4][j])
sol,pivs=solve(M,rhs,lambda v:0 not in v)
assert all(abs(v)>Q("1e-10") for v in pivs)
P=sol[:4]+[I]
tau,lam=sol[4:]
assert -Q(".000119")<tau<-Q(".000118")
assert Q("8.44e-6")<lam<Q("8.45e-6")
brackets=[("-0.802525901961","-.802525901960"),
          ("-.354028206847","-.354028206846"),
          (".618647123280",".618647123281"),
          ("1.733174029650","1.733174029652")]
roots=[]
for left,right in brackets:
    l,u=map(Q,(left,right))
    assert ev(P,l)*ev(P,u)<O
    roots.append(l.union(u))
new=fixed+roots
sites=d["sites"]+new
assert all(abs(a-b)>Q(".09") for i,a in enumerate(sites) for b in sites[:i])
assert all(abs(ev(Q2,t))>Q(".04") for t in sites)
Om=mul(Bh,P)
omd=[j*z for j,z in enumerate(Om) if j]
w=[(moment(division(Om,[-t,I])[0])+tau)/ev(omd,t) for t in sites]
assert all(Q("3e-10")<abs(v)<Q(".27") for v in w)
print("Live affine six-by-six attachment, four real simple remaining roots, and all fifteen actual scalar weights nonzero.")

for j in range(6):
    p=[t**j for t in nodes]
    v=[dot(w0,p)-t**(j+1)/(j+1) for w0,t in zip(A,nodes)]
    if j<=1:
        assert all(0 in b-(u if j else O) for b,u in zip(v,heights))
    else:
        n=min(j,4)
        v=[u/g for u,g in zip(v,heights)]
        q=interpolation(nodes[:n],v[:n])
        assert all(0 in ev(q,t)-u for t,u in zip(nodes,v))
for j in range(4):
    p=[g*t**j for t,g in zip(nodes,heights)]
    v=[dot(w0,p)/g for w0,g in zip(A,heights)]
    n=min(j+2,4)
    q=interpolation(nodes[:n],v[:n])
    assert all(0 in ev(q,t)-u for t,u in zip(nodes,v))
print("Four actual reverse rows pay all forty original low reads on the reattached common scalar rule.")
