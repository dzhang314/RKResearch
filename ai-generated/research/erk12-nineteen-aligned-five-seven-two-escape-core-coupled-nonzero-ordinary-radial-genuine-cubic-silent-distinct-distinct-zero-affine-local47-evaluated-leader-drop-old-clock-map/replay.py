import sympy as s
from pathlib import Path
from hashlib import sha256
base=Path(__file__).resolve().parent.parent
pins=[["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales","7452359a978a0ffa796766fa828603f42c67e7065e08f25fd7b9268b2109e5d9"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree","9b09487d7e7e4683298b17b8a44e0c3952873fa3407001dc5c9cf2006e86933b"]]
for name,w in pins:
 assert sha256((base/name/'SHA256SUMS').read_bytes()).hexdigest()==w
r=s.symbols('r')
q=lambda x:s.cancel(x)
# Exact values and formal derivative in t at zero.
A=-1;B=-1;Ad=40;Bd=20
hv=(2*r+1)/r**2
hd=-40/(r*(2-r))
k=-hv/3
kd=-(hd+40*hv)/3
a=4*hv/A
ad=-4*hd-160*hv
j=-2/(r*hv)
jd=-j*hd/hv
J=q(-80/(hv*(2-r)))
e=2+j/2
ed=q((jd-J)/2)
xi=s.Rational(1,2)
xid=q(-J/(2*j))
gamma=q(20-8*e+3*j)
gammad=q(-8*ed+3*jd)
D2=5+12*k
D2d=320+12*kd
D1=-3+12*k
N=q(D2/a + gamma*(xi*r-1)/4)
assert N==0
Nd=q((D2d*a-D2*ad)/a**2 + gammad*(xi*r-1)/4 + gamma*xid*r/4)
zeta=q(-Nd/(r*J/j))
lead=q(D1/a-zeta)
beta=q(gamma/4-2*zeta)
pi=q(r*beta/lead)
chi=q(1-3*j/(2*pi))
E=q(2*zeta-2*chi/3-3*e+3*j/2+s.Rational(14,3))

vals=[J,zeta,lead,beta,pi,E]
expected=[80*r**2/(2*r**2-3*r-2),(3*r+1)/(4*r+2),(3*r**2+2*r+2)/(8*r+4),
          -r/(4*r+2),-2*r**2/(3*r**2+2*r+2),(2*r**2+r+2)/(2*r**2+r)]
assert all(q(a-b)==0 for a,b in zip(vals,expected))
print('exact t=0 cancellation: zeta=(3r+1)/(4r+2), pi=-2r^2/(3r^2+2r+2)')
def red(z,u):
 z=q(z).subs(r,u)
 return int(s.numer(z))*pow(int(s.denom(z)),-1,47)%47
d=-r/(2*r+1)
rows=[]
for u in (9,19,28,36,42,43,45):
 assert u not in (0,2,23)
 assert all(red(w,u)!=0 for w in (hv,a,j,J,lead,beta,pi,2-pi/2,zeta+2*beta/pi))
 aa=red(-J/(2-d),u) if u!=9 else None
 bb=red(-pi*J/(j*(2-pi/2)),u)
 row=(u,red(d,u),red(pi/2,u),red(J,u),red(zeta,u),red(E,u),
      red(zeta+beta/2,u),red(zeta+2*beta/pi,u),aa,bb)
 rows.append(row)
 if aa is not None:assert aa!=0 and bb!=0 and aa!=bb
assert [v[:-1]for v in rows]==[
 (9,2,29,36,23,23,0,36,None), (19,20,44,42,14,35,19,42,18),
 (28,16,12,46,16,0,20,1,10), (36,42,35,42,3,24,37,13,41),
 (42,36,34,31,6,0,15,1,41), (43,33,22,26,31,38,4,20,16),
 (45,15,9,11,40,17,32,33,37)]
assert [v[-1]for v in rows[1:]]==[21,34,21,40,4,9]
for v in rows:print('t=0 chart r, harmonic other, late other, Q2/t, zeta, E, h labels, h/l slopes',*v)
T,R=s.symbols('T R')
qt=528*T**4-528*T**3+180*T**2-24*T+1
h1=3-40*T
h2=-2*(4752*T**5-5280*T**4+1800*T**3-240*T*T+1)
h3=-528*T**5
H0=lambda X:2+h1*X+h2*X*X+h3*X**3
assert q(H0(2)+80*T*qt)==0
DH=q((H0(R)-H0(2))/(R-2))
assert s.denom(DH)==1 and DH.subs({T:0,R:2})==-5
print('r=2 chart: exact kappa scale t/(r-2), D_H residue -5')

# r->0 with t=30. The only expansion is an exact algebraic quotient.
v,rr,b,u0,q0,C=s.symbols('v rr b u0 q0 C')
U=1+rr**2*C/(4*b)+(1-rr*u0/4+rr**2*q0)*(-1+rr/2-rr**2*q0/(2*u0))
Z=C/(4*b)+v/(2*b)-q0/(2*u0)-u0/8-q0+5*rr*q0/8-rr**2*q0*q0/(2*u0)
assert q((U-rr**2*Z).subs({u0:-2/b,v:(b-1)/rr}))==0
t=30
d5=lambda X:132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
AA,BB=d5(2*t)%47,d5(t)%47
c1,c3=int(h1.subs(T,t))%47,int(h3.subs(T,t))%47
hq=int(H0(2).subs(T,t))%47
Hq=hq*pow(2,-1,47)%47
c=(16*BB-11*AA-4*c3)%47
zrat=-s.Rational(-2,Hq)*Z.subs({v:s.Rational(c1+1,2),rr:0,b:1,u0:-2,q0:Hq,C:c})
zz=red(zrat,0)
assert (AA,BB,c1,c3,hq,Hq,zz)==(4,36,25,45,24,12,28)
prat=(1-2*zz)*pow(1-zz,-1,47)%47
chi0=(1-3*(-2)*pow(2*prat,-1,47))%47
E0=(2*zz-2*chi0*pow(3,-1,47)-6+14*pow(3,-1,47))%47
assert (prat,chi0,E0,Hq*pow(E0,-1,47)%47)==(9,17,12,1)
T2=prat*Hq*pow(-2,-1,47)%47
assert T2==40
print('affine (30,0): r^2*kappa=1/12, Q2/r^2=12, zeta=28, pi/r=9, E=12, ell+/r^2=1')
print('affine (30,0): near-zero normalized harmonic/late -1,28; near-2 normalized harmonic/late -6,-20')
print('conditional clock and guard map only, no exclusion')
