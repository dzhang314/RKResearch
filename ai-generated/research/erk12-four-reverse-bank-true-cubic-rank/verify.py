"""Exact symbolic checks accompanying the cubic-rank proof."""
import sympy as S
a,b,r,v,Y=S.symbols('a b r v Y',nonzero=True)
T=[0,a,b,r]
Q=[S.prod((Y-t)/(x-t)for t in T if x!=t)for x in T]
fac=lambda x:S.factor(S.cancel(x))
for j in range(4):
    assert fac(sum(p*x**j for p,x in zip(Q,T))-Y**j)==0
for x,p in zip(T[1:],Q[1:]):
    assert fac(p.subs(Y,v))==fac(v*S.prod((v-t)/(x-t)for t in T[1:]if x!=t)/x)
    assert fac(S.diff(p,Y).subs(Y,0))==fac(S.prod(-t/(x-t)for t in T[1:]if x!=t)/x)
for fun,E in [(lambda p:p.subs(Y,v),[x*(x-v)for x in T]),
              (lambda p:S.diff(p,Y).subs(Y,0),[x*x for x in T])]:
    assert all(fac(sum(fun(p)*e*x**k for p,e,x in zip(Q,E,T)))==0 for k in (0,1))
x=r*r*(3*b-2*r)/(6*a*(b-a));y=r*r*(2*r-3*a)/(6*b*(b-a))
e=-a*a/2;f=-x*e/y
l=(f+b*b/2)/a
assert fac(l*a-b*b/2-f)==0
assert fac(x*a+y*b-r*r/2)==0
assert fac(x*a*a+y*b*b-r**3/3)==0
assert fac(x*e+y*f)==0
M=S.Matrix([[1,z,z*z,u]for z,u in zip(T,[0,e,f,0])])
assert fac(M.det()-a*a*b*r*r*(a-b)/(2*(2*r-3*a)))==0
print('Exact Lagrange point and derivative identities, true fourth row and guarded decoder determinant.')
