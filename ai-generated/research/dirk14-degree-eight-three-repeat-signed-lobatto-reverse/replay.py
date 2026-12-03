import sympy as S
from itertools import combinations
from math import prod
from flint import arb,ctx
Q=S.Rational
u=S.Symbol('u')
Z,O=Q(0),Q(1)
x,y,z=O,-O,Q(8,15)
c=[Z,x,y,z,x,y,z]
k=Q(1,3)
h=[Z,Q(-1,4),Q(25,4),Q(2,27),Q(1,4),Q(25,4),Q(2,27)]
W=[O,Q(1,2),Q(1,3),Q(1,5),Q(1,2),-Q(1,3),-Q(1,5)]
def powers(X,j):return S.Matrix([[p**i for p in X] for i in range(1,j+1)])
def solve(X,t):return list(powers(X,len(t)).inv()*S.Matrix(t))
def proper(i,sol):
    return [c[i]-sum(sol)]+list(sol)
def dot(xs,ys):return sum(a*b for a,b in zip(xs,ys,strict=True))
def D(L,i,j):return dot(L,[q**j for q in c[:len(L)]])-c[i]**(j+1)/(j+1)
def U(L,j):return dot(L,[h[a]*c[a]**j for a in range(len(L))])
def f(A,B,t):return A+(t-x)*(B-A)/(y-x)
R=[[Z],[Q(3,4),Q(1,4)]]
R.append(proper(2,solve([x,y],[y*y/2+h[2],y**3/3+k*h[2]])))
D3=[D(R[i],i,3)/h[i] for i in (1,2)]
MH=[U(R[i],0)/h[i] for i in (1,2)]
def target(i):
    return [c[i]**2/2+h[i],c[i]**3/3+k*h[i],c[i]**4/4+h[i]*f(*D3,c[i])]
R.append(proper(3,solve([x,y,z],target(3))))
assert U(R[3],0)==h[3]*f(*MH,z)
L=solve([x,y,z],target(4))
a=(h[4]*f(*MH,x)-L[0]*h[1]-L[1]*h[2]-L[2]*h[3])/(h[4]-h[1])
R.append(proper(4,[L[0]-a,L[1],L[2],a]))
R.append([*R[2],Z,Z,Z])
R[5][2]-=Q(1,17)
R[5][5]+=Q(1,17)
R.append([*R[3],Z,Z,Z])
R[6][3]-=Q(2,19)
R[6][6]+=Q(2,19)
assert all(len(L)==i+1 for i,L in enumerate(R))
for i,L in enumerate(R):
    assert D(L,i,0)==0 and D(L,i,1)==h[i] and D(L,i,2)==k*h[i]
    assert D(L,i,3)==h[i]*f(*D3,c[i]) and U(L,0)==h[i]*f(*MH,c[i])
assert h[1]!=h[4] and all(h[i] for i in range(1,7))
assert D3==[0,Q(26,25)] and MH==[Q(1,4),Q(-267,100)]
groups=[(0,),(1,4),(2,5),(3,6)]
def pool(L):return [sum(W[i]*L[i] for i in I) for I in groups]
for j in range(5):assert pool([D(L,i,j)for i,L in enumerate(R)])==[0]*4
for j in (0,1):assert pool([U(L,j)for L in R])==[0]*4
High=pool([U(L,2)for L in R])
assert High==[0,Q(-5,144),0,0]
assert High[0]==High[2]==High[3]==0 and High[1]!=0
V=S.Matrix([[W[i]*h[i]*c[i]**j for j in range(3)]for i in range(7)])
assert V.rank()==3
P=u*(u-x)*(u-y)*(u-z)
assert S.integrate(P,(u,0,x))==0

assert R==[
    [0],
    [Q(3,4),Q(1,4)],
    [Q(-11,4),Q(17,4),Q(-5,2)],
    [Q(419,3375),Q(-152,3375),Q(-14,1125),Q(7,15)],
    [Q(-17,48),Q(1,21),Q(-1,276),Q(3375,2576),0],
    [Q(-11,4),Q(17,4),Q(-87,34),0,0,Q(1,17)],
    [Q(419,3375),Q(-152,3375),Q(-14,1125),Q(103,285),0,0,Q(2,19)],
]
assert R[4][-1]==0 and all(R[4][j] for j in (1,2,3))
assert R[5][-1] and R[6][-1]
print("Seven literal rational normalized rows; all shared-clock D0-D4/MH/M(XH) pools zero, live height pair split.")
print("The actual projected M(X^2 H) is nonzero only at the live proper clock: normalized coefficient -5/144.")

# Exact moving head identities, independent of the chosen lambda=1/3.
lam,H=S.symbols('lambda H')
A=1/(6*(lam-1))
B=Q(1,2)+A
P3x=(3*lam-1)/2
Ty=powers([x,y],2).inv()*S.Matrix([y*y/2+H,y**3/3+lam*H])
P3y=S.cancel((Ty.dot(S.Matrix([x**3,y**3]))-y**4/4)/H)
MH_y=S.cancel(Ty.dot(S.Matrix([A,H]))/H)
tx=powers([x,y,z],3).inv()*S.Matrix([1,lam,P3x])
assert S.cancel((z-x)*tx[2]-675*(lam-1)/368)==0
Az=Q(8,675)*H
assert S.cancel((y-x)*tx[1]*H+(z-x)*tx[2]*Az)==0
Tz=powers([x,y,z],3).inv()*S.Matrix([
    z*z/2+Az,z**3/3+lam*Az,z**4/4+Az*f(P3x,P3y,z),
])
actual=Tz.dot(S.Matrix([A,H,Az]))-Az*f(B,MH_y,z)
assert S.cancel(actual+23*(6*H*lam-6*H+25)**2/(2551500*(lam-1)))==0
print("Live return gate and first opposite proper marked read verified symbolically, with nonzero lambda-1 guard.")

ctx.dps=172
Zero,One=arb(0),arb(1)
def bb(r):
    q=Q(r)
    return arb(int(q.p))/int(q.q)
def arbdot(a,b):
    return sum((x*y for x,y in zip(a,b,strict=True)),start=Zero)
def nz(x):
    assert 0 not in x,x
    return x
def check(x):
    assert 0 in x and abs(x).upper()<bb("1e-64"),x
def box(a,b):
    return bb((a+b)/2)+arb(0,bb((b-a)/2).upper())
def val(p,x):
    return sum((a*x**i for i,a in enumerate(p)),start=Zero)
def int1(p):
    return sum((a/(i+1)for i,a in enumerate(p)),start=Zero)
def hull(X):
    h=[One]
    for x in X:
        h=[a-x*b for a,b in zip([Zero]+h,h+[Zero],strict=True)]
    return h
J=S.Poly(S.jacobi(6,1,1,2*u-1),u).monic()
for j in range(6):
    assert S.integrate(u**(j+1)*(1-u)*J.as_expr(),(u,0,1))==0
C=[bb(a)for a in reversed(J.all_coeffs())]
dC=[i*a for i,a in enumerate(C)if i]
def isolate(a,b):
    a,b=Q(a),Q(b)
    nz(val(dC,box(a,b)))
    sign=One if nz(val(C,bb(a)))>0 else -One
    assert sign*nz(val(C,bb(b)))<0
    while b-a>Q(1,10**120):
        m=(a+b)/2
        if sign*nz(val(C,bb(m)))>0:
            a=m
        else:
            b=m
    r=box(a,b)
    check(val(C,r))
    return r
L=[isolate(a,b)for a,b in (
    ('.06412992','.06412994'),('.20414990','.20414992'),
    ('.39535038','.39535040'),('.60464960','.60464962'),
    ('.79585008','.79585010'),('.93587006','.93587008'),
)]
xi=L[0]
sites=[Zero]+L+[One]
masses=[int1(hull(sites[:i]+sites[i+1:]))/nz(val(hull(sites[:i]+sites[i+1:]),q))
        for i,q in enumerate(sites)]
assert all(s>bb(".0178")for s in masses)
X=[xi*bb(t)for t in c]
assert X[2]<0<X[3]<xi
for a,b in combinations([Zero,xi,X[2],X[3]]+L[1:]+[One],2):
    assert abs(a-b).lower()>bb(".02")
live=masses[1]
w=[masses[0]]+[live*bb(q)for q in W[1:]]
assert all(abs(q).lower()>bb(".009")for q in w)
for p in (2,3):
    check(w[groups[p][0]]+w[groups[p][1]])
check(w[groups[1][0]]+w[groups[1][1]]-live)
for j in range(14):
    check(arbdot(w,[x**j for x in X])+arbdot(masses[2:],[x**j for x in sites[2:]])-One/(j+1))
M=[[w[i]*xi*bb(a)/nz(w[j])for j,a in enumerate(L)]for i,L in enumerate(R)]
Hraw=[w[i]*xi**2*bb(q)for i,q in enumerate(h)]
def pooled(V):
    return [sum((V[k]for k in I),start=Zero)for I in groups]
for j in range(5):
    T=[]
    for i,L in enumerate(M):
        raw=arbdot(L,[w[k]*X[k]**j for k in range(i+1)])-w[i]*X[i]**(j+1)/(j+1)
        check(raw-w[i]*xi**(j+1)*bb(D(R[i],i,j)))
        T.append(raw)
    for a in pooled(T):
        check(a)
for j in range(3):
    T=[]
    for i,L in enumerate(M):
        raw=arbdot(L,[Hraw[k]*X[k]**j for k in range(i+1)])
        check(raw-w[i]*xi**(j+3)*bb(U(R[i],j)))
        T.append(raw)
    for a,b in zip(pooled(T),([0]*4 if j<2 else High),strict=True):
        check(a-live*xi**(j+3)*bb(b))
    if j==2:
        assert pooled(T)[1]<-bb("1e-9")
print("All real Lobatto supports, seven nonzero individual new masses (two opposite pairs), 14 scalar moments and all 56 raw row reads passed outward.")
