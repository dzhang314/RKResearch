import sympy as s
from itertools import permutations
from flint import nmod_poly
r,q,x,t,e=s.symbols('r q x t e')
def need(v,label):
    if not bool(v):raise RuntimeError(label)
D5=lambda a:132*a**5-330*a**4+300*a**3-120*a*a+20*a-1
P9=(6*r*r-4*r-4)*q*q+(-18*r**3+29*r*r-14*r+5)*q+18*r**3-33*r*r+15*r
# Zero marker: clean triple is an ordered triple of distinct fixed interior roots.
prime=181
roots=[a for a in range(prime) if D5(a)%prime==0]
need(roots==[52,81,91,101,130] and 132%prime,'fixed split roots')
prod=1;count=0
for a,b,c in permutations(roots,3):
    rr=b*pow(a,-1,prime)%prime;ss=c*pow(a,-1,prime)%prime
    z=int(P9.subs({r:rr,q:ss}))%prime
    need(z,'fixed triple')
    prod=prod*z%prime;count+=1
need((count,prod)==(60,153),'all triple product')
print('zero marker all60 fixed triples excluded, product',prod)
# Genuine ninth-stage W from the two independent affine evaluations.
H=x*(x-1)*(x-r);D=(4-2*r)*x*x-3*x+r
M=x**3*(6*x*x-15*x+10);R=M.subs(x,r)
JA=s.integrate(s.expand(H*D),x)
JB=s.integrate(s.expand(H*(x-s.Rational(1,2))*(x-q)),x)
def L(J):return s.factor(J.subs(x,1)+(x-1)*(J.subs(x,r)/R-J.subs(x,1))/(r-1))
LA,LB=L(JA),L(JB)
W=s.cancel((JA.subs(x,q)*LA.subs(x,q)+JB.subs(x,q)*LB.subs(x,q))/(LA.subs(x,q)**2+LB.subs(x,q)**2))
NW,DW=W.as_numer_denom()
def vmod(expr,prime):
    a,b=s.cancel(expr).as_numer_denom()
    need(int(b)%prime,'coefficient denominator')
    return int(a)%prime*pow(int(b)%prime,-1,prime)%prime
prime=131
roots=[a for a in range(prime) if D5(a)%prime==0]
need(roots==[21,41,66,91,111] and 132%prime,'fixed split roots at131')
F=nmod_poly([0,-1,20,-120,300,-330,132],prime);T=nmod_poly([0,1],prime)
def gp(eta):
    G,rem=divmod(F,T-eta)
    need(rem==0 and G.degree()==5 and G[0]==0,'actual fixed shared quotient')
    return G
# Linear fit r=2, quadratic s equation.
need(s.expand(P9.subs(r,2)-3*(4*q*q-17*q+14))==0,'linear ninth equation')
ss=[a for a in range(prime) if (4*a*a-17*a+14)%prime==0]
need(ss==[53,115],'linear scale clock residues')
for q0,w0 in zip(ss,[24,30]):
    need(vmod(DW.subs({r:2,q:q0}),prime) and vmod(W.subs({r:2,q:q0}),prime)==w0,'linear W unit')
    for eta in roots:
        G=gp(eta)
        a0,ra=divmod(G(2*T)-32*G,T)
        b0,rb=divmod(G(q0*T)-w0*G,T)
        need(ra==0 and rb==0 and a0.degree()==3,'linear scale leaders')
        need(a0.gcd(b0).degree()==0,'linear common scale')
    print('linear shared scale residue',q0,'W',w0,'all five eta gcds 0')
# Symbolic scale leader checks, for the actual finite projection.
G=s.cancel(x*(D5(x)-D5(e))/(x-e))
G=s.Poly(G,x)
need(G.degree()==5 and G.coeff_monomial(1)==0 and G.LC()==132,'shared symbolic quotient')
lead=s.factor(132*(r**5-R))
need(s.expand(lead+660*r**3*(r-1)*(r-2))==0,'quadratic scale degree-four leader')
need(s.expand(G.coeff_monomial(x**4)-(132*e-330))==0,'linear scale degree-three leader')
# r=3 modulo131 supplies a nonzero fibre for every eta and both s roots.
r0=3
ss=[a for a in range(prime) if int(P9.subs({r:r0,q:a}))%prime==0]
need(ss==[7,124] and int(P9.coeff(q,2).subs(r,r0))%prime,'full ninth quadratic')
expected=[[124,119,3,19,127],[23,63,31,43,3]]
MR=int(R.subs(r,r0))%prime
for q0,w0,ex in zip(ss,[114,58],expected):
    need(vmod(DW.subs({r:r0,q:q0}),prime) and vmod(W.subs({r:r0,q:q0}),prime)==w0,'quadratic W unit')
    row=[]
    for eta in roots:
        g=gp(eta)
        a0,ra=divmod(g(r0*T)-MR*g,T);b0,rb=divmod(g(q0*T)-w0*g,T)
        need(ra==0 and rb==0 and a0.degree()==4 and b0.degree()==4,'quadratic scale leaders')
        re=int(a0.resultant(b0))
        need(re,'quadratic nonzero inner resultant')
        row.append(re)
    need(row==ex,'specialized complete resultant row')
    print('quadratic r=3 residue',q0,'W',w0,'all scale resultants',row)
print('all marker-zero/linear exclusions and shared quadratic finite-scale certificate PASS')

# Verify the transferred published first-four gate's final actual marker
prime=101
r0,q0,x0,t0,w0,wx=29,72,35,16,71,80
RR=int(R.subs(r,r0))%prime
def FF(y):return y*D5(y)
def OO(y):return ((r0-y)*RR*FF(t0)+(y-1)*FF(t0*r0))%prime
def ZZ(y):return ((r0-1)*RR*FF(t0*y))%prime
need((OO(1),OO(2),OO(6),ZZ(6),FF(6*t0)%prime)==(32,66,0,58,14),'published first-four marker gate')
need(OO(q0)*w0%prime==ZZ(q0) and OO(x0)*wx%prime==ZZ(x0),'actual ninth/tenth residue markers')
print('old guarded four-clean residue: affine root 6, F(scale*root) 14 mod101; shared pole impossible')
