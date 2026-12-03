import sympy as S
Y,r,u,v,z=S.symbols("Y r u v z")
aa,bb,cc,dd,k,y,h=S.symbols("a b c d k y h")
q=S.Rational
def J(P,x):
    return S.Add(*[a*x**(i[0]+1)/(i[0]+1) for i,a in S.Poly(P,Y).terms()])
def eq(A,B):
    assert S.cancel(A-B)==0
P0=Y**2*(Y-y)**2
JF=P0*(Y/5+h); JP=k*P0
eq(S.diff(JF,Y)*JP-S.diff(JP,Y)*JF,k*P0**2/5)
# General degree-four inputs vanishing at origin and exterior,
# with zero primitive at the exterior.
def P(a,b):
    return Y*(Y-v)*(a*(Y**2-q(3,10)*v*v)+b*(Y-v/2))
A,B=P(aa,bb),P(cc,dd)
eq(J(A,v),0);eq(J(B,v),0)
det=A*J(B,Y)-B*J(A,Y)
eq(det,(aa*dd-bb*cc)*Y**4*(Y-v)**4/20)
print("The nonflat-before-exterior Wronskian and the flat-after-exterior determinant have exact prescribed root orders.")

K=5*r*r-14*r+5
def red(F):
    a,b=S.fraction(S.cancel(F))
    f=S.Poly(K,r,domain=S.QQ.frac_field(u,v,z,Y))
    A=S.Poly(a,r,domain=f.domain).rem(f)
    B=S.Poly(b,r,domain=f.domain).rem(f)
    return (A*B.invert(f)).rem(f).as_expr()
def integrated_card(xs,d,stop):
    return J(S.prod((Y-a)/(d-a) for a in xs if a!=d),stop)
F4=Y*(Y-1)*(Y-r)*(Y-v)
A0=3*v*v-5*(1+r)*v+10*r
t=r**3*(r-2)*(u-1)/(6*(r-u)*(2*r-1))
qsites=[0,S.Integer(1),r,v]
L1,Lr=[integrated_card(qsites,d,v) for d in qsites[1:3]]
E=(1-u)*L1/6+(r-u)*t*Lr
M=r*r*v*v-3*r*r*v+6*r*r-r*v*v-3*r*v+v*v
eq(J(F4,v),-v**3*A0/60)
eq(E,-v**3*(u-1)*M/(72*(r-v)*(2*r-1)*(v-1)))
eq(S.resultant(A0,M,v),4*r*r*K**2)
vv=5*(r+1)/6
assert red(A0-3*(v-vv)**2)==0
print("Erased-third exterior: the first physical scalar and mixed gates force the two Kr roots and the actual double exterior clock.")
C=(11-5*r)/80
assert red(C)!=0
sites=[0,S.Integer(1),r,vv]
p=sum(g*S.prod((Y-b)/(a-b)for b in sites if b!=a)for a,g in zip(sites,(0,q(1,6),t,0)))
assert red(J((Y-u)*p,u)-C*u**3*(u-vv)**3/(u-r))==0
xs=sites+[z]
N1,Nr=[integrated_card(xs,d,z) for d in xs[1:3]]
assert red((1-u)*N1/6+(r-u)*t*Nr-C*z**3*(u-1)*(z-vv)**3/((z-1)*(z-r)))==0
assert red(J(F4.subs(v,vv),1)+(45*r-19)/120)==0
assert red(J(F4.subs(v,vv),r)-(2579*r-1805)/75000)==0
assert all(red(e)!=0 for e in (45*r-19,2579*r-1805,r,r-1,r-2,2*r-1))
print("Both actual Kr embeddings: live erased-label return, other independent repeats, and fresh live exterior fail their original guarded reads.")
