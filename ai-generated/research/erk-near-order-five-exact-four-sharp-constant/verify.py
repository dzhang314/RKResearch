#!/usr/bin/env python3
"""Exact algebra for the asymptotic optimum of the exact4 five-stage class."""
import sympy as S
from fractions import Fraction as F
from functools import lru_cache
from math import prod
R=S.Rational
v=S.symbols('v');t=S.symbols('t');K,W,AA,FF,HH=S.symbols('K W AA FF HH')
u=t;k=1+K*t;w=1+W*t*t;a=2-5*t+AA*t*t;U=t-AA*t*t
s2=R(1,40)+FF*t*t;chi=R(1,120)+HH*t*t
p0=(U+u)/6;q0=(3*U+4*u)/24
rho=-1-4*(w-1)*(1+1/(1-AA*t)) # analytic u/U
s1=(u+v)/12-u*v/6+a*(s2-v/24)+(k-v)*U/24
s3=u/24+a*chi
cad=w/24+rho*chi
cac2=u/8+a*cad+w*U/24
c2d=(v+w)/8-v*w/6+rho*(s2-v/24)
c4=u/4+a*c2d+(k+w)*q0-k*w*p0
E=[20*s1-1,40*s2-1,60*s3-1,120*chi-1,30*cad-1,15*cac2-1,10*c2d-1,5*c4-1]
rates=[-AA/3+40*FF+5*K/6,40*FF,AA/2+120*HH,120*HH,
       -3*W/4-30*HH,-AA/8-3*W/4-30*HH,(20*v-9)*W/12-10*FF]
rates.append(AA/12+rates[-1]-5*K/24)
def eq(x,y=0):assert S.cancel(x-y)==0,(x,y)
for e,r in zip(E,rates):
    eq(e.subs(t,0));eq(S.diff(e,t).subs(t,0));eq(S.diff(e,t,2).subs(t,0)/2,r)
print('All eight Type-II analytic rates and vanishing lower powers pass.')

B=(3-5*v)/(60*(1-v));L0=R(1,2)-1/(60*B*v)
D=v*v/2;z0=1/(60*B*v*v)
b3=1/(30*v*v*(1-v)**2)
eq((v-1)*b3*D,-R(1,24)+B/2)
Sb=R(1,3)-b3*v*v+2*B
B2=R(1,2)-b3*v-Sb+B
eq(B2,(5*v-2)/(60*v))
eq(B*L0,-(5*v*v-5*v+2)/(120*v*(1-v)))
print('Type-II limiting coefficient identities pass.')
# Square relation, independent of perturbation params.
x,uu,aa,pp,qq,kk,ww=S.symbols('x uu aa pp qq kk ww')
f=lambda xx:xx*(xx-uu)*(xx-v)
Hpol=S.cancel(((kk*pp-qq)**2*f(ww)-(qq-ww*pp)**2*f(kk))/(kk-ww))
assert S.Poly(Hpol,uu,v,kk,ww,pp,qq).as_expr()==Hpol
assert S.degree(Hpol,uu)<=1 and S.degree(Hpol,v)<=1
eq(Hpol.subs({uu:0,kk:1,ww:1,pp:R(1,3),qq:R(7,24)}),(13-14*v)/576)
T=R(1,4)-v/3
m0=((13-14*v)/576-T/(576*B))/(B*(1-v))
eq(m0,R(1,3)-(5*v-2)**2/(8*(5*v-3)**2))
nom=R(1,5)-uu/2+uu*uu/3-aa/5+uu*aa/4+aa*aa/20
eq(nom.subs(aa,2-5*uu),uu*uu/3);eq(S.diff(nom,aa).subs(aa,2-5*uu),-uu/4)
J=5*(5*v-2)**2/(8*(5*v-3)**2)
rates.append(-J-rates[7]+2*rates[6])
print('Exact square-moment quotient, nominal identity, and ninth rate pass.')
# Type-I weak constants for both radical limits.
rt=S.sqrt(6)
for sign in (1,-1):
    U0=(6+sign*rt)/10;V0=(6-sign*rt)/10;g0=20*U0-6;q0=g0/(5*U0);a0=2-5*U0
    cs=[-6*q0,3*a0*q0,2-4*q0,2*a0*q0,8]
    sm=S.simplify(sum(map(abs,cs)))
    A00=(R(1,3)+rt/8)if sign==1 else (R(2,3)+5*rt/24)
    weak=S.simplify(g0/sm*A00/6)
    exact=R(41,4176)+rt/261 if sign==1 else R(13,240)-11*rt/720
    assert S.simplify(weak-exact)==0 and S.simplify(weak-R(1,144)).is_positive
    print('Type-I sign',sign,'lower constant',weak,float(weak))
# All linear identities in the dual inequalities.
r1,r2,r3,r4,r5,r6,r7,r8,r9=rates;p=(9-20*v)/9
diff=r3-r4
eq(5*K/6,r1-r2+R(2,3)*diff)
eq(r6,r5-diff/4)
eq(r7,p*r5+p*r4/4-r2/4)
eq(r8,diff/6+r7-5*K/24)
eq(r9,-J-diff/6+r7+5*K/24)
eq(-r2/4-diff/6+5*K/24,-r1/4-diff/3+5*K/12)
# Derive the two upper envelopes algebraically, their inequalities follow
# from the bounded-residual signs in the proof.
Z=S.symbols('Z')
Lp=R(7,4)+2*p;dp=5*p/16
Lm=R(23,12)+3*p/4;dm=R(5,12)
eq(Z*(R(5,4)+5*p/4)-(5*K/4-3*Z)*(p/4+R(1,6))+5*K/24,Lp*Z-dp*K)
eq(Z*(R(5,4)+5*p/4)+(p/4-R(1,3))*(-2*Z)+5*K/12,Lm*Z+dm*K)
assert -R(10,54)+R(5,12)*R(7,4)-R(5,144)*2>0
print('All signed-rate dual identities and sign-comparison lower bound pass.')
# Competitive interval algebra.
A=(5*v*v-5*v+2)/(2*v*(3-5*v));g=A*B
eq(g,1/(60*v*(1-v))-R(1,24))
eq(A-1,(5*v-2)*(3*v-1)/(2*v*(3-5*v)))
eq(J.subs(v,R(9,20)),R(5,72))
assert R(5,288)>R(1,144)
eq(S.diff(A,v),-(5*v*v-10*v+3)/(v*v*(5*v-3)**2))
eq(S.diff(B,v),-1/(30*(1-v)**2))
eq(S.diff(J,v),25*(5*v-2)/(4*(3-5*v)**3))
eq(S.diff(dp,v),-R(25,36))
eq(S.diff(g,v),-(1-2*v)/(60*v*v*(1-v)**2))
assert R(5,8)-R(25,1296)-R(125,62208)>0
# Exact crossing polynomial and rational isolation.
cross=S.factor(J*A/B-(7+3*p)/16)
P=1250*v**6-16125*v**5+38700*v**4-40680*v**3+22482*v*v-6363*v+720
eq(cross,5*P/(24*v*(5*v-3)**4))
assert cross.subs(v,R(21,50))<0 and cross.subs(v,R(9,20))>0
assert S.Poly(P,v).count_roots(R(21,50),R(9,20))==1
print('Exact crossing polynomial, interval signs, and derivative enclosures pass.')
# Attaining parameters: symbolic rates in v, with J equality at root.
kap=S.cancel(B/A);sub={K:kap,AA:kap,FF:-kap/160,HH:-kap/480,W:-kap/4}
zz=kap/4
rv=[S.cancel(q.subs(sub,simultaneous=True))for q in rates]
exp=[zz,-zz,zz,-zz,zz,zz/2,zz*(R(1,4)+3*p/4),zz*(-R(1,4)+3*p/4)]
for x,y in zip(rv[:8],exp):eq(x,y)
eq(rv[8]+zz,kap*(7+3*p)/16-J)
eq(zz*A*A,g/4)
root=S.nsolve(P,.4234,prec=60)
print('Attaining symbolic rate identities pass.')
print('v* ≈',str(root));print('sharp constant ≈',str(S.N((g/4).subs(v,root),50)))

# Independent full rational-function witness at a very close rational clock.
# Its exact lower-order identities and rate limits are replayed, without
# using the algebraic root in the tableau calculations.
v0=R(4234102651,10**10)
ka=S.cancel(kap.subs(v,v0));kk=1+ka*t;ww=1-ka*t*t/4
aa=2-5*t+ka*t*t;U0=t-ka*t*t
ss2=R(1,40)-ka*t*t/160;chi0=R(1,120)-ka*t*t/480
Q=S.cancel
DD=Q(v0*(v0-t)/aa)
BB=Q((aa*(ss2-v0/24)+(kk-v0)*U0/24)/(kk*(kk-t)*(kk-v0)))
EE=Q((ss2-v0/24)/(BB*(kk-v0)));z=Q(chi0/(BB*DD))
rr=Q((3*U0+4*t-4*ww*(U0+t))/U0);TT=R(1,4)-(t+v0)/3+t*v0/2
b4=Q(BB*rr/(kk-ww));b3=Q((R(1,8)-ww/6-rr*BB*EE)/((v0-ww)*DD))
b5=Q((TT-b4*kk*(kk-t)*(kk-v0))/(ww*(ww-t)*(ww-v0)))
b2=Q((R(1,2)-b3*v0-b4*kk-b5*ww)/t);b1=Q(1-b2-b3-b4-b5)
FF0=Q((R(1,6)-b3*DD-b4*EE)/b5);l3=Q((kk/24-ss2)/((kk-v0)*DD))
x=Q(DD/t);y=Q((EE-z*v0)/t);s=Q(BB/b5);a53=Q((l3-b4*z)/b5)
a52=Q((FF0-a53*v0-s*kk)/t)
AT=((),(t,),(Q(v0-x),x),(Q(kk-y-z),y,z),(Q(ww-a52-a53-s),a52,a53,s))
bt=(b1,b2,b3,b4,b5)
@lru_cache(None)
def size(q):return 1+sum(map(size,q))
@lru_cache(None)
def fac(q):return size(q)*prod(map(fac,q))
@lru_cache(None)
def trees(n):
    if n==1:return ((),)
    all0=[q for k in range(1,n)for q in trees(k)]
    def part(r,start):
        if not r:yield ()
        for i in range(start,len(all0)):
            q=all0[i];j=size(q)
            if j<=r:
                for a in part(r-j,i):yield (q,)+a
    return tuple(part(n-1,0))
@lru_cache(None)
def phi(q):
    if not q:return (S.Integer(1),)*5
    return tuple(Q(prod(x))for x in zip(*(av(s)for s in q)))
@lru_cache(None)
def av(q):
    v=phi(q);return tuple(Q(sum(a*v[j]for j,a in enumerate(row)))for row in AT)
def weight(q):return Q(sum(b*x for b,x in zip(bt,phi(q))))
rvals=[]
for n in range(1,6):
    for q in trees(n):
        e=Q(fac(q)*weight(q)-1)
        if n<=4:assert e==0
        else:rvals.append(S.limit(e/t**2,t,0))
M0=max(abs(S.limit(t*x,t,0))for x in [a for row in AT for a in row]+list(bt))
assert M0==A.subs(v,v0)
product=max(map(abs,rvals))*M0**2
assert product<R(1,144)
assert abs(float(product)-float((g/4).subs(v,root)))<1e-10
for n in (1000,10000,1000000):
    eps=R(1,n);cap=max(1,*[abs(x.subs(t,eps))for x in [a for row in AT for a in row]+list(bt)])
    delta=max(abs((fac(q)*weight(q)-1).subs(t,eps))for q in trees(5))
    print('rational-near-v* 1/t',n,'tM',float(cap/n),'deltaM²',float(delta*cap*cap))
print('Full rational-function near-root witness: lower8 exact, limiting product',float(product))
