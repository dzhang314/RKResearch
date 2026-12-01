"""Exact guarded elimination for dependent true cubic actions, including the singular old pivot."""
from pathlib import Path
from hashlib import sha256
import os
import sympy as S
root=Path(os.getenv('RK_RESEARCH_DIR',str(Path(__file__).resolve().parent.parent)))
src=root/'erk12-twenty-f8-dense-five-zero-rank'/'verify.py'
assert sha256(src.read_bytes()).hexdigest()=='5cab9100010a2b578f1fb129e992ea6cdd36aebd40fefd630aa58b562a730f5d'
Y,t,r,n,v,s,gam=S.symbols('Y t r n v s gamma')
Q=S.Rational
eq=lambda x,y=0:S.cancel(x-y)==0
I=lambda f,x:S.cancel(sum(c*x**(j+1)/(j+1)for (j,),c in S.Poly(f,Y).terms()))
q=Y*(Y-1)
assert eq(S.Matrix([[I(x,y)for x in (q,Y*q)]for y in (1,t)]).det(),-t*t*(t-1)**2/24)
print('full old cubic rank seven: losing actual t,r columns contradicts the independent two primitive reads')
P=Y*(Y-1)*(Y-t)*(Y-r)
S_t=t*t*(2*t-3)+n
G_t=t**3*(t-2)+(2*t-1)*n
assert eq((t**4-2*t*t+n).subs(n,-t*t*(2*t-3)),t*t*(t-1)**2)
assert eq(2*(t+1)*S_t-3*(t**4-2*t*t+n),G_t)
Ja=2*(t+1)*(2*r-3)-3*(r*r-2)
A=(t-1)*n*r*r*Ja+v*((t-r)*n*(2*t-1)-(r-1)*t**3*(t-2))
assert eq(A,(t-1)*n*(2*(t+1)*(r*r*(2*r-3)+v)-3*(r**4-2*r*r+v))-(r-1)*v*G_t)
B=S.cancel(60*((t-1)*n*I(P,r)-(t-r)*n*v*I(P,1)-(r-1)*v*I(P,t)))
F=sum(S.cancel(P/(Y-h))/S.diff(P,Y).subs(Y,h)*a for h,a in [(1,1),(t,n),(r,v)])
assert eq(F.subs(Y,0)) and eq(F.subs(Y,1),1) and eq(F.subs(Y,t),n) and eq(F.subs(Y,r),v)
C=(t-1)*n*I(F,r)-(t-r)*n*v*I(F,1)-(r-1)*v*I(F,t)
D=4*r*t-2*r-5*t*t+3*t
J=2*r*t-4*r-3*t+5
H=r*t*t-4*r*t+r+t*t+t
assert eq(S.resultant(A,B,v),-6*n*r*r*(r-1)*(r-t)*(t-1)*((r-1)*D*n+t**3*(r-t)*J))

nv=-t**3*(r-t)*J/((r-1)*D)
vv=r*r*(r-t)*J/(t-1)**2
a0=-t**3*(t-1)**3*(-Ja)/((r-1)*D)
b0=-r*t**3*(t-1)**3*(3*r*r-5*r*t-5*r+10*t)/((r-1)*D)
assert eq(A.subs(n,nv),a0*(v-vv))
assert eq(B.subs(n,nv),b0*(v-vv))
pres=3*r*r-5*r*t-5*r+10*t
assert eq(S.resultant(Ja,pres,t),-r*(3*r*r-12*r+10))
assert eq(pres.subs(r,2),2)
rp=3*r*r-12*r+10
t0=(6*r-5)/5
assert all(eq(S.rem(S.expand(x.subs(t,t0)),rp,r))for x in [Ja,pres,D,J])
assert eq(S.rem(S.expand((r*(3*r-5)-5*(r-2)*t0)),rp,r))
assert eq(C.subs({n:nv,v:vv}),2*r*r*t**3*(r-t)**3*J*H/((t-1)*D**2))
assert eq(G_t.subs(n,nv),-t**3*(t-1)*H/((r-1)*D))
print('regular A/B alignment, with genuine simultaneous-zero guard: H=0 forces the old pivot to zero, which is retained')

def pairdet(P0,F0,n0):
    aa,bb=I(P0,s),I(F0,s)
    cc=((t-s)*I(P0,1)+(s-1)*I(P0,t)/n0)/(t-1)
    dd=((t-s)*I(F0,1)+(s-1)*I(F0,t)/n0)/(t-1)
    return S.cancel(aa*dd-bb*cc)
dt=t*t-4*t+1
r0=-t*(t+1)/dt
assert eq(S.resultant(dt,t*(t+1),t),6)
assert eq(r0.subs(t,2),2) and eq(r0.subs(t,Q(1,2)),1)
n0=-t**3*(t-2)/(2*t-1)
v0=S.factor(vv.subs(r,r0))
assert eq(nv.subs(r,r0),n0)
p0=S.cancel(P.subs(r,r0))
f0=S.cancel(F.subs({r:r0,n:n0,v:v0}))
dtgt=s*s*(s-1)*(s-t)*(s*dt+t*(t+1))**2/(10*(t-2)*(2*t-1)*dt)
assert eq(pairdet(p0,f0,n0),dtgt)
print('regular first-unshared determinant has only the original early collisions, even at the vanished old pivot')

# Exceptional D=J=0: exact reduction on both roots of the same quadratic.
assert eq(D.subs(t,Q(1,2)),Q(1,4))
T=5*t*t-14*t+5
rr=t*(5*t-3)/(2*(2*t-1))
assert eq(J.subs(r,rr),(t-1)*T/(2*t-1))
def reduction(expr,*params):
    K=S.QQ.frac_field(*params) if params else S.QQ
    p=S.Poly(T,t,domain=K)
    a,b=map(lambda u:S.Poly(u,t,domain=K),S.cancel(expr).as_numer_denom())
    return S.factor((a*S.invert(b,p)).rem(p).as_expr())
r1=5*(t+1)/6
assert eq(reduction(rr-r1))
aa=reduction(A.subs(r,r1),n,v)
bb=reduction(B.subs(r,r1),n,v)
assert eq(aa,-v*(225*n*t-125*n+1189*t-505)/250)
assert eq(bb,-v*(36875*n*t-15625*n+12251*t-5545)/3750)
res=reduction(S.resultant(S.cancel(aa/v),S.cancel(bb/v),n))
assert eq(res,-8*(167969*t-70605)/15625)
assert S.gcd(S.Poly(T,t),S.Poly(res,t)).degree()==0
assert eq(reduction(C.subs({r:r1,v:0}),n),n*(25*n*t-20*n+31*t-20)/27)
assert T.subs(t,Q(4,5))!=0
nn=(20-31*t)/(25*t-20)
assert eq(reduction(G_t.subs(n,nn)))
pe=reduction(P.subs(r,r1),Y)
fe=reduction(F.subs({r:r1,v:0,n:nn}),Y)
assert eq(reduction(pairdet(pe,fe,reduction(nn))+s*s*(s-1)*(s-t)*(s-r1)**2/5,s))
print('quadratic exceptional fibres force rho=0 and the singular old pivot, then have the same forbidden first-unshared determinant')
