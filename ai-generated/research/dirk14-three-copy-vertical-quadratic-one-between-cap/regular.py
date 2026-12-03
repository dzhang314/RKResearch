#!/usr/bin/env python3
import sympy as S
Y,r,u,delta=S.symbols("Y r u delta")
R=S.Rational
C=S.cancel
f=lambda a:S.factor(a)
g0=R(1,6);g2=g0+delta
la=3*(r-1)*(r-2);hr=r**3/(36*(r-1));hd=delta*(r-R(1,2))/la
td=R(1,2)-delta/(r-1);tr=delta/(r*(r-1));d2=C((g2/2+hd-g0*td)/delta)
h_v=[R(0),hr,hd]
slope=lambda x,t: C((x[1]-x[0])/(1-r))
aff=lambda yz: C(yz[0]+slope(yz,None)*(Y-r))
P=aff([C((6*hr+(r/2-6*hr/r)*r**4-r**5/5)/hr),C((td+tr*r**4-R(1,5)-R(9,5)*g2)/hd)])
Q=aff([C(r/2-6*hr/r),C(tr*hr/hd+d2)])
def J(p):return S.integrate(S.expand(p),Y)
F4=Y*(Y-1)*(Y-r)*(Y-u)
hu=C(-J(F4).subs(Y,u)/(P.subs(Y,u)-(1+r+u)*la))
def power_pivot(nodes, yy,hh,R4=None):
 L=[S.prod(Y-a for j,a in enumerate(nodes)if j!=i)/S.prod(x-a for j,a in enumerate(nodes)if j!=i) for i,x in enumerate(nodes)]
 moments=[yy**2/2,yy**3/3,yy**4/4+la*hh]
 if R4 is not None:moments.append(yy**5/5+P.subs(Y,yy)*hh)
 res=[C(sum(S.Poly(LK,Y).nth(j)*v for j,v in enumerate(moments))/x) for LK,x in zip(L,nodes)]
 rep=C((hh-g0*res[0])/delta)
 return res,rep
ss,rep=power_pivot([R(1),r,u],u,hu)
F=C(ss[1]*hr+rep*hd+ss[2]*hu-hu*Q.subs(Y,u))

assert S.diff(P,delta)==S.diff(Q,delta)==0
j4=S.factor(J(F4).subs(Y,u)/u**3)
d4=S.factor(P.subs(Y,u)-(1+r+u)*la)
assert S.factor(S.resultant(S.fraction(j4)[0],S.fraction(d4)[0],u)) == (
    -162*r*(r-1)**2*(2*r-5)*(5*r-2)*(r*r-3*r+1))
assert C(F+u**3*(r-u)*(u-1)*(r*r*u+r*r-4*r*u+r+u)**2/(
    12*(r-2)*(r-1)*(4*r*r*u+r*r-13*r*u+r+4*u)**2))==0
hpolar=S.symbols("hpolar")
sp,rp=power_pivot([R(1),r,r+1],r+1,hpolar)
gate=C(sp[1]*hr+rp*hd+sp[2]*hpolar-hpolar*Q.subs(Y,r+1))
rpol=r*r-3*r+1
def red(expr):
    nn,dd=S.fraction(C(expr))
    return C(S.rem(nn,rpol,r)*S.invert(S.rem(dd,rpol,r),rpol,r))
hh=-(65*r-25)/(36*(2*r-1))
fac=(18*r-47)*(2592*r-1296)/2160
assert red(gate-fac*(hpolar-hh)**2)==0
assert S.gcd(S.fraction(fac)[0],rpol)==1
print("Free split drops out; exact fifth marked square and scalar-polar resultant checked.",flush=True)
u0=C(-(r*r+r)/(r*r-4*r+1))
hu=C(hu.subs(u,u0));hs=[hr,hd,hu]
ss=list(map(lambda v:C(v.subs(u,u0)),ss));rep=C(rep.subs(u,u0))
zs=[r,R(1),u0]
def Lfit(vals):
 return C(sum(c*S.prod(Y-z0 for j,z0 in enumerate(zs)if j!=i)/S.prod(z-z0 for j,z0 in enumerate(zs)if j!=i)for i,(z,c) in enumerate(zip(zs,vals))))
C2=Lfit([
 C((6*hr+(r/2-6*hr/r)*r**5-r**6/6)/hr),
 C((td+tr*r**5-R(1,6)-2*g2)/hd),
 C((sum(q*z0**5 for q,z0 in zip(ss,[1,r,u0]))-u0**6/6)/hu)])
R2=Lfit([C((r/2-6*hr/r)*r),
 C(tr*hr*r/hd+d2),
 C((ss[1]*hr*r+rep*hd+ss[2]*hu*u0)/hu)])
assert all(S.diff(f0,delta)==0 for f0 in (C2,R2))
yhil=C(ss[1]*hr*r+rep*hd+ss[2]*hu*u0)
assert S.gcd(S.fraction(yhil)[0],5*r*r-14*r+5)==1
assert C(hu+r**3*(r+1)**2*(2*r-1)*(5*r*r-14*r+5)/(36*(r-1)*(r*r-4*r+1)**4))==0
print("The potential zero fifth height fails the original Yh read.",flush=True)
z=S.symbols('z')
F5=S.Poly(Y*(Y-1)*(Y-r)*(Y-u0)*(Y-z),Y)
TT=C(la*F5.nth(3)+P*F5.nth(4)+C2)
k=C(-J(F5.as_expr()).subs(Y,z)/TT.subs(Y,z))
a,b=power_pivot([R(1),r,u0,z],z,k,True)
f1=f(C(a[1]*hr+b*hd+a[2]*hu+a[3]*k-k*Q.subs(Y,z)))
f2=f(C(a[1]*hr*r+b*hd+a[2]*hu*u0+a[3]*k*z-k*R2.subs(Y,z)))

def major(p,d):
    factors=[a for a,k0 in S.factor_list(S.fraction(p)[0])[1]
             if S.degree(a,z)==d and k0==1 and S.degree(a,r)>0 and a!=z-r]
    assert len(factors)==1,factors
    return factors[0]
g1,g2=major(f1,1),major(f2,2)
common=z**3*(z-r)*(z-1)*((r*r-4*r+1)*z+r*r+r)**3
for expr, gate in ((f1,g1),(f2,g2)):
    c0=S.cancel(S.fraction(expr)[0]/(common*gate))
    assert c0.is_Rational and c0!=0
assert S.factor(S.resultant(g1,g2,z)) == (
    10*r**2*(r-2)**3*(r-1)**2*(r+1)**2*(2*r-1)**3*(r*r-4*r+1)**3)
print("Regular sixth: separated original H and YH resultant has only guarded-away ratios.",flush=True)
jp=S.factor(C(J(F5.as_expr()).subs(Y,z)/z**3))
dp=S.factor(C(TT.subs(Y,z)))
assert S.factor(S.resultant(S.fraction(jp)[0],S.fraction(dp)[0],z)) == (
    540*r**4*(r-1)**3*(r+1)**2*(r*r-4*r+1)**3*(r*r-3*r+1)
    *(7*r*r-22*r+7)**2*(r**3-4*r*r+6*r-7)*(7*r**3-6*r*r+4*r-1))
print("Regular fifth: complete original sixth scalar-polar resultant checked.",flush=True)
