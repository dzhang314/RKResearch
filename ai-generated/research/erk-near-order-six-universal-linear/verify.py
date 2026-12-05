#!/usr/bin/env python3
"""Exact replay of the three product identities, masks, and signed cancellation."""
from fractions import Fraction as F
import sympy as S
R=S.Rational
u,v,k,w,x,t,y=S.symbols('u v k w x t y')
A=S.zeros(6,6)
for i,c0 in enumerate((0,u,v,k,w,x)):
 if i:
  for j in range(1,i):A[i,j]=S.symbols(f'a{i+1}{j+1}')
  A[i,0]=c0-sum(A[i,j] for j in range(1,i))
one=S.ones(6,1);c=A*one;C=S.diag(*c);I=S.eye(6)
b=S.Matrix([[*S.symbols('b1:7')]]);d=A*c;e=A*d;ell=b*A;m=b*C*A;beta=720*ell
Y=(b*A**2)[3];B=720*Y;X=(beta*A)[2];Gamma=(beta*A)[1]
chi=(beta*A**2*d)[0];mu=(beta*A*d)[0];D=d[2];E=d[3];z=A[3,2]
f=lambda t:t*(t-u)*(t-v);fC=C*(C-u*I)*(C-v*I);h=A*C*(C-u*I)*one
def eq(p,q=0):assert S.cancel(p-q)==0
Po=(b*A**2*fC*one)[0];Q5=(b*(C-k*I)*(C-x*I)*fC*one)[0]
J5=(ell*(C-k*I)*fC*one)[0];Lo=((m-x*ell)*fC*one)[0]
eq(Po,Y*f(k));eq(Q5,b[4]*f(w)*(w-k)*(w-x))
eq(J5,ell[4]*f(w)*(w-k));eq(Lo,b[4]*A[4,3]*(w-x)*f(k))
eq(Po*Q5,J5*Lo)
Ko=(ell*(C-w*I)*h)[0];Q4=(b*(C-w*I)*(C-x*I)*fC*one)[0]
J4=(ell*(C-w*I)*fC*one)[0];Ho=(b*(C-w*I)*(C-x*I)*h)[0]
eq(Ko,(k-w)*ell[3]*h[3]);eq(Q4,b[3]*f(k)*(k-w)*(k-x))
eq(J4,ell[3]*f(k)*(k-w));eq(Ho,b[3]*h[3]*(k-w)*(k-x))
eq(Ko*Q4,J4*Ho)
eq((b*(C-w*I)*(C-x*I)*e)[0]*Po,chi*Q4/720)
eq(Q4-Q5,(k-w)*(b*(C-x*I)*fC*one)[0])
print('All three arbitrary triangular support product identities pass.')

integ=lambda p:S.integrate(p,(t,0,1))
P=(1-2*u-2*v+5*u*v)/120
Q=integ(f(t)*(t-k)*(t-x))
J=integ(f(t)*(t-k)*(1-t))
L=R(1,24)-(u+v)/15+u*v/8-x*(R(1,20)-(u+v)/12+u*v/6)
eq(Q.subs(x,1),-J);eq(L.subs(x,1),-P)
F1=S.cancel((J*L-P*Q)/(x-1))
assert S.Poly(F1,u,v,k).as_expr()==S.expand(F1)
eq(F1.subs(u,0),(10*k*v**2-10*k*v+3*k-v)/7200)
K=R(1,90)-u/40-w*(R(1,60)-u/24)
Q=integ(f(t)*(t-w)*(t-x))
J=integ(f(t)*(t-w)*(1-t))
H=R(1,18)-u/10-(w+x)*(R(1,15)-u/8)+w*x*(R(1,12)-u/6)
poly=v*(150*u**2*w**2-180*u**2*w+45*u**2-120*u*w**2+150*u*w-40*u+30*w**2-40*w+12)-u*(15*w**2-20*w+6)
eq(J*H-K*Q,(x-1)*poly/21600)
eq(poly.subs({u:0,w:1}),2*v)
S0=R(1,36)-(w+x)/30+w*x/24
eq(Q-720*P*S0,(w+x-2)*(-5*u*v+u+v)/60+(w-1)*(x-1)*(-45*u*v+10*u+10*v)/60)
eq(Q.subs({u:0,x:1,w:1}),(1-2*v)/60)
assert S0.subs({w:1,x:1})==R(1,360)
print('Exact target polynomial differences (10), (14), (16) pass.')

# Leading support and new smooth-ratio masks.
eq(chi,B*z*D);eq(mu,X*D+B*E)
eq(Gamma,beta[2]*A[2,1]+beta[3]*A[3,1]+beta[4]*A[4,1])
eq(Gamma*u+X*v+B*k,(beta*d)[0])
eq(beta[4]*(d[4]-A[4,1]*u),X*v+B*k-beta[3]*z*v)
a,U,Bs,Xs,chis,bs4=S.symbols('a U B X chi beta4',nonzero=True)
Ds=v*(v-u)/a;Es=(k*(k-u)-6*U/Bs)/a;zs=chis/(Bs*Ds);mus=Xs*Ds+Bs*Es
eq((v-u)*(Xs*v+Bs*k),a*mus+6*U-Bs*k*(k-v))
eq((v-u)*(Xs*v+Bs*k-bs4*zs*v),a*mus+6*U-Bs*k*(k-v)-a*chis*bs4/Bs)
s1=v+k+w;s2=v*k+v*w+k*w
g=lambda y,t:t**2-(s1-y)*t+s2-s1*y+y*y
gC=C**2-(s1-y)*C+(s2-s1*y+y*y)*I
Gb=(b*C*(C-x*I)*gC*one)[0]-b[1]*u*(u-x)*g(y,u)
Gbeta=(beta*C**2*gC*one)[0]-beta[1]*u*u*g(y,u)
for i,a0 in enumerate((v,k,w),2):
 other=[c0 for c0 in (v,k,w)if c0!=a0]
 G=(a0-other[0])*(a0-other[1])
 eq(Gbeta.subs(y,a0),beta[i]*a0*a0*G)
 eq(Gb.subs(y,a0),b[i]*a0*(a0-x)*G)
 eq(a0*Gb.subs(y,a0), (a0-x)*Gbeta.subs(y,a0)*b[i]/beta[i])
eq((beta*C*(C-v*I)*(C-k*I)*(C-w*I)*one)[0],beta[1]*u*(u-v)*(u-k)*(u-w))
eq((beta*(C-v*I)*(C-k*I)*d)[0],beta[4]*d[4]*(w-v)*(w-k))
# Last-node constants and original-mask limit
assert F(1,4)*F(1,6)-F(1,5)**2==F(1,600)
x0=F(5,6);g6=F(1,5)/x0;b60=g6/x0**3
assert b60==F(1296,3125) and F(1,4)-g6==F(1,100)
assert F(1,5)-x0*F(1,4)==F(-1,120)
print('Early-node masks, smooth clock ratio and last-node recovery pass.')

# Exact algebra of the signed physical cancellation: use independent
# symbolic evaluation values of the bounded rational function.
rv,rk,rw,lv,lk,lw,B2,B3,B4,B5,A32,A42,A52=S.symbols(
 'rv rk rw Lv Lk Lw beta2 beta3 beta4 beta5 a32 a42 a52')
Qv=(rv-rw)/(v-w)*lv;Qk=(rk-rw)/(k-w)*lk
B3=lv/(v*v*(v-k)*(v-w));B4=lk/(k*k*(k-v)*(k-w))
eq(((rv-rw)*B3*v*(v-u)+(rk-rw)*B4*k*(k-u))/a,
    (Qv*(1-u/v)-Qk*(1-u/k))/(a*(v-k)))
eq((Qv*(1-u/v)-Qk*(1-u/k))/(v-k),
    (Qv-Qk)/(v-k)*(1-u/v)+Qk*u/(v*k))
eq(rv*B3*A32+rk*B4*A42+rw*B5*A52,
   rw*(B3*A32+B4*A42+B5*A52)+(rv-rw)*B3*A32+(rk-rw)*B4*A42)
print('Exact divided-difference cancellation (29)–(30) passes.')
