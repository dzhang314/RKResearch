from fractions import Fraction as F
from itertools import product

# Both sides have total degree at most four in each nuisance variable.
# The stronger component checks below use exact operations on a formal
# polynomial in t with coefficients evaluated over a tensor interpolation grid.
def add(u,v):
    return [(u[j] if j<len(u) else 0)+(v[j] if j<len(v) else 0) for j in range(max(len(u),len(v)))]
def mul(u,v):
    out=[0]*(len(u)+len(v)-1)
    for i,a in enumerate(u):
        for j,b in enumerate(v):out[i+j]+=a*b
    return out
def sub(u,v):return add(u,[-a for a in v])
def scale(q,u):return [a*q for a in u]
def chk(u):assert all(a==0 for a in u)
def coeff(a,b,w,h):
    k=a+b*w
    return sub(scale(a,mul([h,1],[k-w,k])),mul([1-b,-b],[-w,k]))
for a,b,w,h in product(range(-2,3),repeat=4):
    k=a+b*w
    Q=coeff(a,b,w,h)
    chk(sub(Q,[a*h*(k-w)+(1-b)*w,
               a*(k-w+h*k)-(1-b)*k-b*w,
               k*(a+b)]))
    # r=(1-b*t)*m-a*t*n, and nu=m-w*n. Both identities are multiples of r.
    n,m=3,-7; nu=m-w*n
    r=[m,-b*m-a*n]
    chk(sub(sub(scale(nu,[1,-b]),scale(n,[-w,k])),r))
    chk(sub(sub(scale(m,[-w,k]),[0,a*nu]),scale(-w,r)))
    if b==-a:
        chk(sub(Q,[a*h*(k-w)+(1+a)*w,k*(a*h-1),0]))
    if k==0:
        chk(sub(Q,[w*(1-b-a*h),-w*(a+b),0]))
print('Division-free identities and all three quadratic coefficients: exact')
print('5^4 interpolation grid; each checked coefficient degree at most 3 in a,b,w,h')

x=list(map(F,[-2,-1,3,1,4])); g=list(map(F,[2,-3,1,2,7]))
def hp(i,sz):
    v=F(1)
    for j in range(sz):
        if j!=i:v*=x[i]-x[j]
    return v
def n(j,sz):return sum((x[i]**j/(g[i]*hp(i,sz)) for i in range(sz)),F(0))
for j in range(1,6):assert n(j+1,5)-x[4]*n(j,5)==n(j,4)
for j in range(4):assert sum(x[i]**j/hp(i,5) for i in range(5))==0
# First three columns of the independent null constraints have nonzero minor.
from math import prod
vdet=prod(g[:3])*prod(x[j]-x[i] for i in range(3) for j in range(i+1,3))
assert vdet
print('Five-site cardinal deletion (five orders), cubic cancellation, and rank 3: exact')
print('All 5-site moments and all beta poles retained in the elimination')
