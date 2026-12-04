
import sympy as S
from functools import cache
from collections import Counter
w,x=S.symbols('w x')
Q=S.Rational
I=S.Integer
A=[[],[Q(2,3)],[Q(1,4),Q(3,4)],[I(1),-I(3),I(4)],[-I(1),I(6),-I(4),I(1)]]
k=w*w*(w-2)/12
A.append([w*(2*w*w-9*w+12)/12,0,-w*w*(w-3)/3,(-12*k+2*w**3-3*w*w)/12,k])
@cache
def size(t):return 1+sum(size(x)for x in t)
@cache
def FF(t):
    a=[UU(x)for x in t]
    return [S.factor(S.prod(v[i]for v in a))for i in range(6)]
@cache
def UU(t):
    ff=FF(t)
    return [S.factor(size(t)*sum(x*y for x,y in zip(r,ff)))for r in A]
def graft(t):
    yield tuple(sorted(t+((),)))
    for j,u in enumerate(t):
        for v in graft(u):yield tuple(sorted(t[:j]+(v,)+t[j+1:]))
P=[{()}]
for _ in range(4):P.append({u for t in P[-1] for u in graft(t)})
ix=[]
for t in [t for X in P[:4]for t in sorted(X)]:
    M=S.Matrix([FF(v)for v in ix+[t]]).subs(w,Q(3,2))
    if M.rank()>len(ix):ix.append(t)
print('pivots',ix)
FFm=S.Matrix([FF(v)for v in ix])
u=FFm.inv().multiply(S.Matrix([x**size(t)/size(t)for t in ix]))
U=[S.factor(v)for v in u]
print('sixth tape coeff',U[-1])
H=[]
for j,t in enumerate(sorted(P[4])):
    v=S.factor(5*sum(x0*y0 for x0,y0 in zip(U,FF(t)))-x**5)
    H.append(v)
print('H(2)',[S.factor(v.subs(x,2))for v in H])
for j in (3,5,8):
    e=H[0].subs(x,2)*H[j]-H[j].subs(x,2)*H[0]
    print('independence bush',j,S.factor(e))

assert S.cancel(H[0].subs(x,2)*H[5]-H[5].subs(x,2)*H[0]+Q(20,3)*x**2*(x-2)**2*(x-w))==0
assert S.cancel(H[0].subs(x,2)*H[3]-H[3].subs(x,2)*H[0]-5*x**2*(x-2)**2*(-5*w**2+4*w*x+6*w-4*x)/(3*(w-1)))==0
