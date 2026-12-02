#!/usr/bin/env python3
"""Exact chronological vertical tap cap, including undivided polar height."""
from math import prod
from sympy import CRootOf, Poly, QQ, Rational as R, cancel, fraction, resultant, symbols

Y,Z,H=symbols("Y Z H")
r,u=R(1,2),R(1,5)
def cs(f): return cancel(f)
def ev(f,a): return f.subs(Y,a)
def J(f):
    return sum(c*Y**(k[0]+1)/(k[0]+1) for k,c in Poly(f,Y).terms())
def fit(xs,ys):
    return sum((v*prod((Y-b)/(a-b) for b in xs if b!=a) for a,v in zip(xs,ys)),0)

ell=3*(r-1)*(r-2)
hr=r**3/(36*(r-1))
hu=-u**3*(2*r-u)/(36*(r-1)*(r-2*u))
M3=Y*(Y-r)*(Y-u)
M4=M3*(Y-Z)
K3=ell-6*ev(M3,1)
assert K3==3*(r-1)*(r-2*u) and K3
P=cs(fit([r,u],[6*(1-r**3)+3*r**5/(10*hr),
                (r+u)*ell+6*ev(M3,1)-ev(J(Y*M3),u)/hu]))
K=cs(P-(r+u+Z)*ell-6*ev(M4,1))
w=cs(-ev(K,0)/K.diff(Y))
assert w==(40*Z+7)/54 and K.diff(Y)==-R(81,400)
L=cs(fit([r,u,w],[-ev(J(Y*M4),r)/hr,-ev(J(Y*M4),u)/hu,0]))
assert not cs(ev(K,w)) and not cs(ev(L,w))
p=cs(fit([0,r,u,Z],[0,hr,hu,H]))
a=cs(ev(J(p),r)/(hr*(r-w))-ev(J(p),u)/(hu*(u-w)))
assert not cs(a.diff(H)+R(6561,20)/(Z*(2*Z-1)**2*(5*Z-1)*(200*Z-19)))
hz=cs(-a.subs(H,0)/a.diff(H))
assert not cs(hz-Z*(275*Z**3-294*Z**2+90*Z-7)/81)
p=cs(p.subs(H,hz))
k=(Y-w)*p
Theta=cs(fit([r,u],[ev(J(k),t)/(h*(t-w)) for t,h in zip([r,u],[hr,hu])]))
D=cs(L-Y*K)
N=cs(Y*J(M4)-J(Y*M4))
F=cs(D**2*M4*J(k)+(N-D*p)*(Y-w)*(D*J(M4)+N*K)-N*D*M4*(Y-w)*Theta)
removed=Y**4*(Y-r)**2*(Y-u)**2*(Y-w)**2
ww=(w-r)*(w-u)
A=cs(ww*(K+(Z-Y)*K3)-(Z-Y)*K3*(Y-r)*(Y-u))
B=cs(ww*(J(Y*M3)-Y*J(M3)))
T=cs(D*B+N*A)
Tc=-540*Y**3+(950*Z+497)*Y**2-(980*Z+77)*Y+230*Z-7
ratio=cs(T/(Y**3*(Y-r)*(Y-u)*(Y-w)*Tc))
assert ratio and not ratio.has(Y)
G4,d4=fraction(cs(F/removed))
G4=Poly(G4,Y,Z,domain=QQ)
assert G4.degree(Y)==4 and not d4.has(Y)
assert Poly(d4,Z).sqf_part().monic()==Poly((2*Z-1)*(200*Z-19),Z).monic()
c,d=fraction(ratio)
assert not c.has(Z) and not d.has(Z)
q2=Poly(205*Z**2-139*Z+7,Z,domain=QQ)
q5=Poly(315000*Z**5+84000*Z**4-93700*Z**3+33495*Z**2-4149*Z+161,Z,domain=QQ)
assert q2.is_irreducible and q5.is_irreducible
R0=Poly(resultant(G4.as_expr(),Tc,Y),Z,domain=QQ)
model=Poly((200*Z-19)**2*(2*Z-1)**4,Z,domain=QQ)*q2**2*q5**2
assert R0.degree()==20 and R0.monic()==model.monic()
print("Exact eliminated factors: two forbidden collisions, one irreducible quadratic and one irreducible quintic.")

def eval_family(q):
    E=QQ.algebraic_field(CRootOf(q.as_expr(),0))
    assert E.mod.degree()==q.degree()
    x=Poly(Y,Y,domain=E)
    z=E.unit
    O,U=E.zero,E.one
    c=lambda v:Poly.from_dict({(0,):v},Y,domain=E)
    n=lambda u:E.from_sympy(u)
    def conv(f):
        g=Poly(f,Y,Z,domain=QQ)
        d={}
        for (j,k),u in g.terms():
            d[j]=d.get(j,O)+n(u)*z**k
        return Poly.from_dict({(j,):u for j,u in d.items()},Y,domain=E)
    def pe(f,t):
        a=O
        for b in f.rep.to_list(): a=a*t+b
        return a
    def tr(f):
        a,b=fraction(cs(f))
        bb=conv(b)
        assert bb.degree()==0 and bb.rep.nth(0)
        return conv(a).mul_ground(U/bb.rep.nth(0))
    a,b=tr(G4.as_expr()),tr(Tc)
    g=a.gcd(b)
    return E,x,z,c,n,pe,tr,g

E,x,z,c,n,e,t,g=eval_family(q2)
assert g==x-c(z)
print("On both real quadratic embeddings the sole common fourth clock is the forbidden original z.")

E,x,z,c,n,e,t,g=eval_family(q5)
v=(n(R(269500,711))*z**4+n(R(304850,2133))*z**3-n(R(605990,6399))*z**2+
   n(R(196349,6399))*z-n(R(53809,31995)))
assert g==x-c(v)
for a0 in [0,1,r,u,Z,w]:
    assert v!=e(t(a0),v)
assert e(t(M4),v)
assert not e(t(D),v) and not e(t(N),v)
av,bv=e(t(A),v),e(t(B),v)
assert av and bv
h=-bv/av
assert h
m=e(t(J(k)),v)+(h-e(t(p),v))/e(t(M4),v)*(v-e(t(w),v))*(e(t(J(M4)),v)+h*e(t(K),v))
m-=h*(v-e(t(w),v))*e(t(Theta),v)
assert m
print("Every quintic solution is polar: D=N=0. The unique undivided tap height fails the undivided invariant mark.")

# Optional independent guard at the earlier actual z=3/20 fixture:
# This evaluates the true tap polynomial, not its floating residual.
qv=Poly(G4.as_expr().subs(Z,R(3,20)),Y,domain=QQ)
assert qv.is_irreducible and qv.count_roots(R(".33822"),R(".33823"))==1
assert qv.gcd(Poly(Tc.subs(Z,R(3,20)),Y,domain=QQ)).is_one
print("The previously verified positive local quartic stays valid but cannot pay this raw grade-transfer tap.")
