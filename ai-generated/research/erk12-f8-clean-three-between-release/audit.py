"""Independent original-row replay of the moving third-sensor reduction on a real exact test mesh."""
from fractions import Fraction
from functools import reduce
from math import prod
import sympy as S
from kernel import ndim6

X=S.symbols("X")
Q2=X*X-S.Rational(37994219213764,22282619964893)*X+S.Rational(1767383164760201,2451088196138230)
rad=S.discriminant(Q2,X)
assert rad>0
K=S.QQ.algebraic_field(S.sqrt(rad))
def aQ(a,b=1):
    return K.convert(S.Rational(a,b))
z,o=aQ(0),aQ(1)
sq=K.from_sympy(S.sqrt(rad))
def rt(a):
    assert a==K.convert(rad)
    return sq
nodes=[aQ(a,b)for a,b in [(1,5),(13,100),(2,5),(1,25),(29,50),(3,10)]]
res,dat=ndim6(nodes,aQ,rt,True)
Y=dat["Y"]
p,s,u,w,t,r=Y
p0=nodes[0]
a,b=[a/p0 for a in dat["full"][6:]]
assert len(set(dat["full"]+[z,o]))==10
assert all(g!=z for g in dat["gy"])
def mul(A,B):
    T=[z]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):T[i+j]+=a*b
    return T
def nod(A):
    return reduce(mul,([-v,o]for v in A),[o])
def ev(A,x):
    a=z
    for v in reversed(A):a=a*x+v
    return a
def I(f,x):
    return x*ev([v/(j+1)for j,v in enumerate(f)],x)
def rtrows(A,b):
    M=[list(r)+[v]for r,v in zip(A,b)]
    for i in range(len(A)):
        j=next(j for j in range(i,len(A))if M[j][i]!=z)
        M[i],M[j]=M[j],M[i]
        va=M[i][i]
        M[i]=[v/va for v in M[i]]
        for j in range(len(A)):
            if j!=i:
                v=M[j][i];M[j]=[a-v*b for a,b in zip(M[j],M[i])]
    x=[r[-1]for r in M]
    for a,b in zip(A,b):assert sum((p*q for p,q in zip(a,x)),z)==b
    return x
def dot(a,b):return sum((x*y for x,y in zip(a,b)),z)
N=nod([z,o,*dat["full"]])
assert I(N,o)==I([z]+N,o)==z
for u0 in (z,o):
    f=nod([o-u0,*dat["full"]])
    assert I(f,o)/ev(f,u0)!=z
g,k,e,B=dat['g'],dat['k'],dat['eps'],dat['beta']
D=dat["d"];P=dat["Ps"];phi=dat["phi"];G=dat["gy"]
c=[z,a,b,o]
j=b*(b-a)/(a*(2-3*a))
d=[z,-a*a/2,a*j-b*b/2,z]
fact=-a*(3*b-2)/2
shear=3*a*b-2*a-2*b+3
shelf=lambda j:[v**j for v in c]
M=[shelf(i)for i in range(3)]+[d]
p1=rtrows([v[:3]for v in M[:3]],[o,o/2,o/3])
assert dot(p1,d)==z

Taps=[(g,k,e,z),(z,z,z,z),(B,z,z,z),(*dat["tW"],z,z),(*dat["tT"],z),tuple(dat["tR"])]
parents=[s,u,w,t]
def physical(c,x):
    rhs=[c**(m+1)/(m+1)-dot(x,[t**m for t in parents])for m in range(3)]+[z]
    return rtrows(M,rhs)

# The first four sites prove the two aliases; their row actions and their
# strict new earlier inputs are then checked separately on every effective row.
for i,(y,x) in enumerate(zip(Y,Taps)):
    low=physical(y,x)
    assert dot(low,[a*b for a,b in zip(c,d)])==fact*D[i]
    assert dot(low,[v**3 for v in c])+dot(x,[v**3 for v in parents])-y**4/4==P[i]+shear*D[i]
    assert dot(low,d)==z
    if i==3:assert x[2]==x[3]==z
    if i==4:assert x[3]==z
assert e!=z and dat['rank']!=z and dat['tR'][-1]!=z and dat['tR'][-2]!=z
# Highest fifth primitive and compensating literal p1 coefficient.
M5=sum(x*y**5 for x,y in zip(dat["ww"],Y))
assert M5/5-dot(dat['delt'],[y**4 for y in parents])-dat['h']==z

# Recompute original ker-chi raw residuals, without using normalized JZ,JH.
F=[z,z,t,-(1+t),o]
F0=[z,(phi[0]*t-phi[4]/t)/(t-1),(phi[4]/t-phi[0])/(t-1)]
lag=lambda i,y:prod((y-a)/(Y[i]-a)for j,a in enumerate(Y[:3])if j!=i)
true=[]
for P,V in [(F,[z]*6),(F0,phi)]:
    xx=[ev(P,y)-V[i] for y,i in zip(parents,[1,2,3,4])]
    val=[-I(P,y)+dot(tap,xx)for y,tap in zip(Y,Taps)]
    true.append([G[i]*val[i]-sum(G[j]*lag(j,Y[i])*val[j]for j in range(3))for i in [3,4,5]])
Z=ev(dat["Z"],w)
assert Z!=z
assert true[0]==[-res[2],z,z]
assert true[1]==[-res[3],-res[4]/Z,z]
assert dat["rank"] != z
print("exact real degree-eleven control mesh with third-sensor release: all 18 true lower moments and 12 raw actions paid")
print("all six original ker-chi residuals exactly match the normalized projection; strict w/t and independent r donor directions live")
assert any(v!=z for v in res)
print("control mesh is not a zero of the five coupled early gates")
