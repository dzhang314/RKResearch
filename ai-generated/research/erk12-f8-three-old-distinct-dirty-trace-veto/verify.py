"""Exact sparse rational-function replay of the actual first and second rows."""
from sympy import QQ
from sympy.polys.fields import field
from itertools import permutations
from math import prod
Q,u,z,s,t=field('u,z,s,t',QQ)
O,Z=Q(1),Q(0)
def det(M):
    return sum(((-1)**sum(p[i]>p[j]for i in range(len(p))for j in range(i+1,len(p)))*
                prod(M[i][j]for i,j in enumerate(p))for p in permutations(range(len(M)))),Z)
def rep(M,j,r):return [v[:j]+[w]+v[j+1:] for v,w in zip(M,r)]
def solve(M,r):
    d=det(M);assert d
    return [det(rep(M,j,r))/d for j in range(len(M))]
def itp(Y,Z0,t):
    return sum((v*prod((t-y)/(Y[i]-y)for j,y in enumerate(Y)if i!=j)
                for i,v in enumerate(Z0)),Z)
def dot(x,y):return sum((u*v for u,v in zip(x,y)),Z)
def df(u,z,s):
    return -4*s*u*u*z+4*s*u*z*z+12*s*u*z+s*u-4*s*z-2*u*u*z-u*u-4*u*z*z-2*u*z
def s0(u,z):
    return 3*u*(2*z+1)/(2*(u+2*z))
def em(u,z,t):
    return itp([u,O],[2*u/3,((z+O/2)*u-O/3)/z],t)
def fm(u,z,t):
    return itp([u,O],[Z,-(z+O/2)*u/(2*z)],t)
assert em(u,-O/2,t)==2*t/3 and not fm(u,-O/2,t)
assert fm(u,-u/2,t)==(t-u)/2
h0=-u*u/2
tap=(z+O/2)/u
A=[[u,O,-O],[u*u,O,-em(u,z,s)],[h0,z,-fm(u,z,s)]]
rhs=[s*s/2,s**3/3,Z]
f=df(u,z,s)
pi=2*s*(u+2*z)-3*u*(2*z+1)
assert det(A)==-u*f/(12*z*(u-1))
assert det(rep(A,2,rhs))==-u*s*s*pi/12
assert df(u,z,s0(u,z))==u*(2*z+1)*(-2*u+2*z+3)*(6*u*z+u-4*z)/(2*(u+2*z))
assert s0(u,u-3*O/2)==u and s0(u,-u/(6*u-4))==O
al,be,Hs=solve(A,rhs)
assert Hs==s*s*z*(u-1)*pi/f
print('original first Cramer tests; denominator-loss at s=u or s=1, exceptional old ratios checked',flush=True)
V=itp([u,O,s],[Z,tap*u*h0/z,(al*u*h0+be*z)/Hs],t)
P=itp([u,O,s],[u*u/2,(tap*u**3-O/4)/z,(al*u**3+be-s**4/4)/Hs],t)
B=[[u,O,s],[u*u,O,s*s],[h0,z,Hs]]
assert det(B)==-s*u*u*(s-1)*(s-u)*(u+2*z)*(2*z+1)**2/(2*f)
r=solve(B,[t*t/2,t**3/3,Z])
h=solve(B,[O,em(u,z,t),fm(u,z,t)])
V0=[u*h0,z,s*Hs]
P0=[u**3,O,s**3]
D0=3*u*(2*z+1)**2*pi
D1=12*u*z*(u-1)*(u+2*z)*(2*z+1)**2*pi
N00,N0h=D0*dot(V0,r),D0*(dot(V0,h)-V)
N10,N1h=D1*(dot(P0,r)-t**4/4),D1*(dot(P0,h)-P)
assert all(p.denom==Q.ring.one for p in (N00,N0h,N10,N1h))
W=-9*t*t*u**3*z*(s-t)**2*(t-1)*(t-u)*(u-1)*(u+2*z)*(2*z+1)**5*pi
assert N0h*N10-N1h*N00==W
print('literal second 3×3 rank and both original degree-one affine numerators verified')
print('exact nonzero undivided old u/1, first s and second t collision determinant')
