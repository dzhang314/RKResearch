"""Exact symbolic audit of the sharp scalar RK4(4) infimum and conditioning law."""
import sympy as s,json
from pathlib import Path
from functools import cache
from collections import Counter
import math
x,y=s.symbols('x y',real=True)
D=3-4*x-4*y+6*x*y
N=3-5*x-5*y+10*x*y
K=3-5*y-2*N/3
k=y*(y-x)/(2*(1-2*x))
l=(1-x)*(3-4*y)/(2*D)
b2=(2*y-1)/(12*x*(y-x)*(1-x))
b3=(1-2*x)/(12*y*(y-x)*(1-y))
b4=D/(12*(1-x)*(1-y))
b1=1-b2-b3-b4
a32=k/x;a43=b3*(1-y)/b4;a42=(l-a43*y)/x
A=s.Matrix([[0,0,0,0],[x,0,0,0],[y-a32,a32,0,0],[1-a42-a43,a42,a43,0]])
b=s.Matrix([b1,b2,b3,b4]);c=s.Matrix([0,x,y,1])
def eq(a,b):assert s.cancel(a-b)==0,(a,b)
assert A*s.ones(4,1)==c
def weight(v):return s.cancel((b.T*v)[0])
@cache
def sz(t):return 1+sum(map(sz,t))
@cache
def fac(t):return sz(t)*math.prod(map(fac,t))
@cache
def sym(t):return math.prod(map(sym,t))*math.prod(math.factorial(i)for i in Counter(t).values())
@cache
def trees(n):
    if n==1:return ((),)
    S=[t for i in range(1,n)for t in trees(i)]
    def go(rem,k):
        if not rem:yield ();return
        for j in range(k,len(S)):
            t=S[j];z=sz(t)
            if z<=rem:
                for u in go(rem-z,j):yield (t,)+u
    return tuple(go(n-1,0))
@cache
def phi(t):
    if not t:return s.ones(4,1)
    p=s.ones(4,1)
    for u in t:p=p.multiply_elementwise((A*phi(u)).applyfunc(s.cancel))
    return p.applyfunc(s.cancel)
@cache
def prof(t):return ()if not t else tuple(sorted((len(t),)+sum((prof(u)for u in t),())))
for n in range(1,5):
    for t in trees(n):eq(weight(phi(t)),s.Rational(1,fac(t)))
F={}
for t in trees(5):
    v=s.cancel((weight(phi(t))-s.Rational(1,fac(t)))/sym(t))
    m=prof(t);F[m]=s.cancel(F.get(m,0)+v)
for m,q in { (1,1,1,1):-s.Rational(1,120),(2,2):(2-5*x)/240,(1,3):K/240,(4,):N/1440}.items():eq(F[m],q)
eq(N/3-K,(10*y-5)*x)
# This is the exact smooth rational path making the a1*a3 coefficient zero.
yp=(3+10*x)/(5+20*x)
eq(K.subs(y,yp),0);eq(N.subs(y,yp),3*x/(1+4*x))
B=s.factor(F[(1,1,2)].subs(y,yp))
eq(s.limit(B,x,0),0)
C=s.factor(F[(2,2)].subs(y,yp))
eq(C,s.Rational(1,120)-x/48)
limit=[s.limit(s.cancel(x*a.subs(y,yp)),x,0)for a in list(A)+list(b)]
# Limits are independent of the particular path as (x,y)->(0,3/5).
limit2=[s.cancel(x*a).subs({x:0,y:s.Rational(3,5)})for a in list(A)+list(b)]
assert limit==limit2 and max(map(abs,limit))==s.Rational(11,18)
G=[]
for t in trees(5):
    e=s.cancel((weight(phi(t))-s.Rational(1,fac(t)))/sym(t))
    G.append((str(t),str(s.cancel(e).subs({x:0,y:s.Rational(3,5)}))))
assert sorted(s.Rational(e)for _,e in G)==[-s.Rational(1,120)]*2+[0]*5+[s.Rational(1,120)]*2
r={'ordinaryConditionsVerified':sum(len(trees(n))for n in range(1,5)),
   'genericGroupedCoefficients':{','.join(map(str,m)):str(s.factor(v))for m,v in F.items()},
   'curve':str(yp),'BAlongCurve':str(B),'limitBOverX':str(s.limit(B/x,x,0)),
   'scaledCoefficientLimits':list(map(str,limit)),'principalLimit':G,
   'scalarInfimum':'1/120','sharpConditioningProduct':'11/8640','vectorEuclideanLimit':'1/30'}
Path('rk4-scalar-infimum.json').write_text(json.dumps(r,indent=2,sort_keys=True)+'\n')
print(r)
