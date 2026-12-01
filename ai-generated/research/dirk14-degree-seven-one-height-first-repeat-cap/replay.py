"""Zero/rank strata and actual seventh in the one-height early-repeat architecture."""
from math import prod
from sympy import QQ, Poly, Rational, cancel, invert, sqrt, symbols
from sympy.polys.fields import field
from sympy.polys.rings import ring

F,r,x=field("r x",QQ)
O,Z=F.one,F.zero
P,t=ring("t",F)
L,g=ring("g",F)
def ev(p,u):
    return sum((a*(u**j if j else O)for (j,),a in p.items()),Z)
def J(p,u):
    return sum((a*u**(j+1)/(j+1)for (j,),a in p.items()),Z)
def ip(xs,ys):
    return sum((a*prod((t-w)/(u-w)for w in xs if w!=u)for u,a in zip(xs,ys)),P.zero)
def cards(xs):
    return [prod((t-w)/(u-w)for w in xs if w!=u)for u in xs]
H=O/6
B=3*(r-1)*(r-2)
D=r*r-4*r+1
E=5*r*r-14*r+5
U=r*r-3*r+1
gamma=(r-O/2)/B
z=-r*(r+1)/D
gz=-r**3*(r+1)**2*(2*r-1)*E/(36*(r-1)*D**4)
gr=r**3/(36*(r-1))
dd=-H
gp=gamma*dd
xc=[Z,O,r,O,z]
gh=[Z,Z,gr,gp,gz]
hh=[Z,H,Z,Z,Z]
A=[[Z],[O/2,O/2],[J(v,r)for v in cards([Z,O,r])]]
wrep=O/2+H/(r-1)+gamma
wr=dd/(r*(r-1))
w1=O/2-dd/(r-1)
A.append([O-w1-wr,w1-wrep,wr,wrep])
b0,b1,br,bz=[J(v,z)+B*gz*v.get((3,),Z)for v in cards([Z,O,r,z])]
A.append([b0,gz/H,br,b1-gz/H,bz])
def apply(values):
    return [sum((a*b for a,b in zip(row,values)),Z)for row in A]
mono=lambda j:[u**j if j else O for u in xc]
def Ds(j):
    return [a-b/(j+1)for a,b in zip(apply(mono(j)),mono(j+1))]
ah=apply(hh); ag=apply(gh); acg=apply([s*u for s,u in zip(gh,xc)])
assert [s-q/2 for s,q in zip(ah,hh)]==gh
assert Ds(1)==[Z]*5 and Ds(2)==hh
assert Ds(3)==[3*h/2+B*g0 for h,g0 in zip(hh,gh)]
T4=ip([r,O],[(Ds(4)[i]-9*hh[i]/5)/gh[i]for i in (2,3)])
R0=ip([r,O],[ag[i]/gh[i]for i in (2,3)])
assert all(d==9*h/5+u*ev(T4,c)for d,h,u,c in zip(Ds(4),hh,gh,xc))
assert all(a==u*ev(R0,c)for a,u,c in zip(ag,gh,xc))

# E=0: the fifth has g=0 and a genuinely new grade-seven, not grade-six, mode.
rr,xx=r.as_expr(),x.as_expr()
ee=E.as_expr()
pE=Poly(ee,rr,domain=QQ.frac_field(xx))
def modE(f):
    N=Poly(f.numer.as_expr(),rr,domain=pE.domain)
    M=Poly(f.denom.as_expr(),rr,domain=pE.domain)
    assert M.gcd(pE).degree()==0
    return N.mul(M.invert(pE)).rem(pE).as_expr()
assert modE(gz)==0
u=modE(acg[4])
assert u==785*rr/3888-Rational(325,3888)
assert Poly(u,rr).gcd(pE).degree()==0
out=[Z,O,r,z,x]
W0,W1,Wr,Wz,Wx=[J(p,x)for p in cards(out)]
mark=Wr*gr-gamma*H*W1
assert modE(mark*(x-1)*(x-r)+(5*r+1)*x**3*(x-z)**3/960)==0
C4=t*(t-1)*(t-r)*(t-z)
assert all(Poly(modE(J(C4,u)),rr).gcd(pE).degree()==0 for u in (O,r))
print("Two real regular fifth profiles with g_z=0 have a genuine high-only axis; the original sixth mark reduces to a guarded nonzero collision product.")

# g_z live: true inherited high action tables and two actual affine compatibility reads.
T5=ip([r,O,z],[(Ds(5)[i]-2*hh[i])/gh[i]for i in (2,3,4)])
R1=ip([r,O,z],[acg[i]/gh[i]for i in (2,3,4)])
assert all(d==2*h+u*ev(T5,c)for d,h,u,c in zip(Ds(5),hh,gh,xc))
assert all(a==u*ev(R1,c)for a,u,c in zip(acg,gh,xc))
data=[Z,O,r,z,x]
w0,w1,wr,wz,wx=[J(p,x)+g*(p.get((3,),Z)*B+p.get((4,),Z)*ev(T4,x))
                for p in cards(data)]
C5=prod((t-u)for u in data)
eq1=J(C5,x)+g*(C5.get((3,),Z)*B+C5.get((4,),Z)*ev(T4,x)+ev(T5,x))
eq2=(w1-g/H)*(1-x)*gp+wr*(r-x)*gr+wz*(z-x)*gz-g*(ev(R1,x)-x*ev(R0,x))
eq3=(w1-g/H)*gp+wr*gr+wz*gz+wx*g-g*ev(R0,x)

l1,n1=eq1.get((1,),Z),eq1.get((0,),Z)
l2,n2=eq2.get((1,),Z),eq2.get((0,),Z)
assert 60*(r-2)*(2*r-1)*E*(l1*n2-l2*n1)==D**2*x**3*(x-1)*(x-r)*(x-z)**3
print("Live g_z: actual separated sixth two-affine determinant has only previous numeric collisions.")

def num(f):
    return Poly(f.numer.as_expr(),rr,domain=QQ)
rho=lambda p,u:B*p.get((3,),Z)+p.get((4,),Z)*ev(T4,u)+p.get((5,),Z)*ev(T5,u)
for q,target in ((O,1),(r,rr**4),(z,rr**4*(rr+1)**3*U.as_expr())):
    u,v=[J(f,q)for f in (C4,t*C4)]
    assert num(u).gcd(num(v)).monic()==Poly(target,rr,domain=QQ).monic()
assert num(rho(C4,Z)).gcd(num(rho(t*C4,Z))).monic()==Poly(rr*(rr-1)*(rr+1),rr,domain=QQ)
print("Exact co-site sixth scalar/feature gates leave only the true U=0 repeated z, without losing either real orientation.")

# The only regular predecessor with r=1/2 has a real low axis instead of c*g.
tt,yy=symbols("t y")
nodes=(Rational(0),Rational(1,2),Rational(1),yy)
pp=prod(tt-q for q in nodes)
cc=prod((tt-q)/(Rational(1,2)-q)for q in nodes if q!=Rational(1,2))
prim=lambda p:Poly(p,tt).integrate().as_expr().subs(tt,yy)
assert cancel(-prim(pp)+Rational(9,5)*Rational(-1,144)*prim(cc)-yy**3*(yy-1)**3/(10*(2*yy-1)))==0
print("Original r=1/2 early-repeat rank stratum also has no separated fifth, via the actual D4 versus Ag comparison.")
from pathlib import Path
from runpy import run_path
dep=Path(__file__).resolve().parent.parent/"dirk14-degree-seven-one-height-double-repeat-six/replay.py"
fixture=run_path(str(dep))["fixture"]
K=QQ.algebraic_field(sqrt(5))
for sign in (1,-1):
    rr=K.from_sympy((3+sign*sqrt(5))/2)
    F,y=field("y",K)
    r=F(rr)
    dd=fixture(F,K,r,-F.one/6)
    Z,O=F.zero,F.one
    J,ev,ca,t,z,H,B,T4,T5,R0,R1,gamma,gr,gz=[dd[k]for k in ("J","ev","cards","t","z","H","B","T4","T5","R0","R1","gamma","gr","gz")]
    G,g=ring("g",F)
    Kp=lambda p:B*p.get((3,),Z)+ev(T4,y)*p.get((4,),Z)+ev(T5,y)*p.get((5,),Z)
    C5=prod(t-u for u in [Z,O,r,z,y])
    q=J(C5,y)+g*Kp(C5)
    weights=[J(p,y)+g*Kp(p)for p in ca([Z,O,r,z,y])]
    a,b,c,d,e=weights
    cent=(1-z)*gamma*(g-H*b)+(r-z)*gr*c+(y-z)*g*e-g*(ev(R1,y)-z*ev(R0,y))
    l,n=q.get((1,),Z),q.get((0,),Z)
    q2,q1,q0=[cent.get((j,),Z)for j in (2,1,0)]
    R=q2*n*n-q1*n*l+q0*l*l

    assert 10*R-y**3*(y-1)*(y-r)*(y-z)**5==Z
    print("Embedding %+d: the actual seventh after the real second repeat has undivided eliminant y^3(y-1)(y-r)(y-z)^5/10."%sign)
