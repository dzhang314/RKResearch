"""Original data and exact next-donor cross on the moving cubic-honest origin."""
from math import prod
from sympy import QQ, Poly, factor
from sympy.polys.fields import field

F,t,a,Y=field('t a Y',QQ)
O=F(1)
p=lambda x:2*t+(1-2*t)*x+a*(x-1)*(x-t)
P=lambda x:(2*t+a*t)*x*x/2+(1-2*t-a*(1+t))*x**3/3+a*x**4/4
assert p(O)==1 and p(t)==t*(3-2*t)
g=1/p(t)
H=lambda x:P(O)*x*(x-t)/(1-t)+g*P(t)*x*(x-1)/(t*(t-1))
A=a*t-a+2*t+1
B=4*a*t-5*a+8*t-4
assert P(Y)-p(Y)*H(Y)==Y*(Y-1)*(Y-t)*(3*a*A*Y-t*(a+2)*B)/(12*(2*t-3))
TT,AA,YY=[q.as_expr()for q in (t,a,Y)]
assert factor(B.as_expr().subs(AA,-(2*TT+1)/(TT-1))-
              3*(3-2*TT)/(TT-1))==0
w=t*(a+2)*B/(3*a*A)
k=3*a*A/(12*(2*t-3))
h=1/p(w)
def I(f,x):
    N=[O,t,w]
    return sum(g0*f(v)*x*prod(x-u for j,u in enumerate(N)if i!=j)/
               (v*prod(v-u for j,u in enumerate(N)if i!=j))
               for i,(v,g0) in enumerate(zip(N,[O,g,h])))
E3=lambda x:(x-1)*(x-t)*(x-w)
E4=lambda x:x*E3(x)
K=lambda x:(1+t+w)*x**4/4-(t+w+t*w)*x**3/3+t*w*x*x/2-x**5/5
L=lambda x:(2*t+a*t)*x**3/3+(1-2*t-a*(1+t))*x**4/4+a*x**5/5+a*K(x)
assert H(Y)==I(P,Y)
assert P(Y)-p(Y)*H(Y)==k*E4(Y)
L3=lambda x:x*p(x)-a*E3(x)
assert (L(Y).diff(Y))==Y*L3(Y) and K(Y).diff(Y)==-E4(Y)
C=Y**3*(Y-1)*(Y-t)*(Y-w)
d=a*a*t*t-4*a*a*t+a*a+4*a*t*t-10*a*t-2*a+4*t*t-4*t+1
N=t*(a+2)*(a*t+a+2*t-1)
Q=d*Y+N
assert ((P(Y)*I(L,Y)-L(Y)*H(Y))/C).numer.as_expr()==(a*Q).numer.as_expr()
assert ((P(Y)*I(K,Y)-K(Y)*H(Y))/C).numer.as_expr()==(-(a*t-a-8*t+16)*Q).numer.as_expr()
assert factor(d.as_expr().subs(AA,(1-2*TT)/(TT+1))-18*TT*(2*TT-1)/(TT+1)**2)==0
x=-N/d
r=H(x)/P(x)
assert r*L(x)==I(L,x) and r*K(x)==I(K,x)
c=(1/r-p(x))/E3(x)
assert c==k*x/H(x)
b=x+a/c
# Literal interpolation of the two fifth inputs on 1,t,w,x.
RR=lambda y:p(y)+c*E3(y)
p0=lambda y: -(RR(y)-c*y**3)/c
q0=lambda y:L3(y)-b*p(y)
for y in [O,t,w,x]:
    assert y**4==y*p0(y)+y*RR(y)/c
    assert y*y*RR(y)==y*q0(y)+b*y*RR(y)
U=lambda y:K(y)-P(y)/c
V=lambda y:L(y)-b*P(y)
assert U(Y).diff(Y)==Y*p0(Y)-Y**4
assert V(Y).diff(Y)==Y*q0(Y)
C1=C*(Y-x)
assert ((U(Y)*I(V,Y)-V(Y)*I(U,Y))/C1).numer.as_expr()==(-Q).numer.as_expr()
print('True cubic-honest zero: exact w and x slopes with all shared-zero factors dispatched')
print('Actual fourth reads pay, with live cubic reciprocal coefficient on the four nonzero donors')
print('Next original fifth cross has the same linear factor and forces v=x')
