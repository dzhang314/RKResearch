"""Evaluate the reverse source minors independently and the scalar interpolation identities."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import prod
from sympy import symbols

p0=1321
def ode(y):
    return (((((132*y-330)*y+300)*y-120)*y+20)*y-1)
roots=[i for i in range(p0) if ode(i)%p0==0]
assert roots==[378,587,661,735,944]
def inv(x):
    return pow(x%p0,-1,p0)
def det(a,b,c):
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def col(s,a):
    p=s*s*(s-2)*inv(4)+s*(s-1)*(s-a)*inv(2*(2-a))
    Fp=s*s*(s-2)**2*inv(4)+(s-a)*s*(s-2)*(s-1)
    k=(s-1)*(s-2)*(s-a)
    return [v%p0 for v in (p,Fp,k)]
dets=[]
for u,v in permutations(roots,2):
    a=2*v*inv(u)%p0
    source=[col(2*j*inv(u)%p0,a) for j in [0,*roots]]
    dets.extend(det(*x)%p0 for x in combinations(source,3))
assert len(dets)==400 and all(dets)
print('All 400 source triples independent modulo 1321; product of these unscaled determinants:',prod(dets)%p0)

# Stronger than genericity: the forward real sign-change argument works for every
# triple; as a cross-check perform exact polynomial factorization in the endpoints.
from sympy import Matrix, factor, integrate
x,s,t,u=symbols('x s t u')
N=x*(x-s)*(x-t)
I=[integrate(N*x**i,x) for i in range(3)]
M=Matrix([[f.subs(x,a) for f in I] for a in (s,t,u)])
num=factor(M.det())
expect=s**3*t**3*u**2*(s-t)**3*(s-u)**2*(t-u)**2/720
assert factor(num-expect)==0
print('Three-by-three forward determinant factors:',num)

# The derivative-weight formula is an identity at symbolic abscissae by Lagrange
# interpolation; exercise both dimensions on nonuniform distinct rational points.
for m in [5,6]:
    z=[Q(i*i-5,3*i+1) for i in range(1,m+1)]
    deriv=[prod(a-b for b in z if a!=b) for a in z]
    for j in range(m-1):
        assert sum(a**j/q for a,q in zip(z,deriv))==0
    assert sum(a**(m-1)/q for a,q in zip(z,deriv))==1
    V=Matrix([[a**j for a in z] for j in range(4)])
    W=Matrix([[a**j/q for a,q in zip(z,deriv)] for j in range(m-4)])
    assert V.rank()==4 and W.rank()==m-4 and (V*W.T).is_zero_matrix
print('Vandermonde kernels at 5 and 6 arbitrary distinct nodes: checked dimensions 1 and 2 and barycentric moments.')
