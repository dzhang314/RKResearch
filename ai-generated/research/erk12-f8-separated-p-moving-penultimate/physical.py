"""Actual old stages and independent first two innovation reads at the certified fifth root."""
from flint import arb
from functools import reduce
from verify import aQ, roots, labels, liveG, nu, pm, ev, prod

o,zero=arb(1),arb(0)
p,t0,s0,v0,u0=labels
t,s,v,u=t0/p,s0/p,v0/p,u0/p
a,b=roots[0]/p,roots[1]/p
g=list(liveG)
gu=sum(c/(i+1)for i,c in enumerate(reduce(pm,
       ([-w,o]for w in [zero,p,t0,s0,v0,arb(1),*roots[:3]]),[o])))
# The written product deletes the actual u root.
z=lambda q,g0: (g[0]*(t-q)+nu*g[1]*(q-1))/(g0*(t-1))
zv=z(v,g[3]);zu=z(u,gu);zs=s**4/(4*s*s-3)
def solve(A,b):
    R=[list(row)+[z]for row,z in zip(A,b)]
    for j in range(len(R)):
        k=next(i for i in range(j,len(R))if 0 not in R[i][j])
        R[j],R[k]=R[k],R[j]
        g=R[j][j]
        R[j]=[x/g for x in R[j]]
        for i in range(len(R)):
            if i!=j:
                q=R[i][j]
                R[i]=[x-q*y for x,y in zip(R[i],R[j])]
    return [r[-1]for r in R]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
x=s*b*(a-b)/(s*(a*a-2*a)+3*a*a)
da=-a*a/2; db=a*x-b*b/2
Ya=2*a/3;Yb=(a*a*x-b**3/3)/db
E1=Ya+(1-a)*(Yb-Ya)/(b-a)
J1=(1-a)*x*da/(db*(b-a))
z0=solve([[a*a-E1*a,b*b-E1*b],[da-J1*a,db-J1*b]],[o/3-E1/2,-J1/2])
p1=[1-sum(z0),*z0];d1=dot(p1,[zero,a,b])-o/2
assert 0 not in d1
C=[zero,a,b,o];D=[zero,da,db,d1]
F=[[o]*4,C,[v*v for v in C],D]
Srow=solve(F,[s,s*s/2,s**3/3,zero]);Es=solve(F,[o,s,s*s,zero])
P2=solve(F,[o,o/2-d1,o/3-E1*d1,-J1*d1])
g0=(1-s)/s**2; G=(2*g0)
P2=[z-G*y for z,y in zip(P2,Es)]+[G]
m=-(s-1)*(4*s*s-3)/(4*(s+3))
gamma=3*(s+1)/(s+3)
f=lambda t: t*t/2+gamma*(t**3/3-t*t/2)-t**4/4
alpha=(nu*m-f(t))/(s*(s-1)*(s+1-gamma))
Cc=[*C,s,o];Dc=[*D,zero,-d1]
def frame(C,D):
    return [[o]*len(C),C,[a*a for a in C],D,[a**3 for a in C],[a*b for a,b in zip(C,D)]]
Trow=solve(frame(Cc,Dc),[t,t*t/2,t**3/3,zero,t**4/4+nu*m,zero])
assert 0 not in G and 0 not in Trow[4] and 0 in Trow[4]-alpha
Co=[*C,o,t];Do=[*D,-d1,zero]
# Any original r read may be paid at its six genuine old predecessors once s is identified.
# These guards check the actual original rank of those six, not a nominal interpolation matrix.
solve(frame(Co,Do),[o,zero,zero,zero,zero,zero])

YY=[o,t,s]
tap=[g0,alpha,zero]
I=lambda A,q: q*ev([a/(i+1)for i,a in enumerate(A)],q)
card=lambda i,Y:prod((Y-z)/(YY[i]-z)for j,z in enumerate(YY)if j!=i)
rr_poly=pm(pm([zero,o],[-o,o]),[-t,o])
# For this actual f, f(p)=f(t)=0, D_s=f(s) and independent real r read is forced.
ds=ev(rr_poly,s)
assert 0 not in ds
Rtap=I(rr_poly,v)/ds+sum(g[i]/g[3]*card(i,v)*(tap[i]-I(rr_poly,YY[i])/ds)for i in range(3))
Rold=solve(frame(Co,Do),[v-Rtap,v*v/2-Rtap*s,v**3/3-Rtap*s*s,zero,v**4/4+zv*m-Rtap*s**3,zero])
assert 0 not in Rtap and 0 not in gu and 0 not in zv and 0 not in zu
# Two actual independent branch reads on the true V fixed by the actual old r=v.
S=pm(rr_poly,[-v,o])
points=[o,t,v]
values=[o,nu,zv]
Bv=[zero]*4
for i,q in enumerate(points):
    prod0=reduce(pm,([-x,o]for j,x in enumerate(points)if j!=i),[zero,o])
    a0=values[i]/(q*prod(q-x for j,x in enumerate(points)if j!=i))
    Bv=[x+a0*y for x,y in zip(Bv,prod0)]
Gmat=[(ev(S,q),ev(Bv,q)-zz)for q,zz in [(s,zs),(u,zu)]]
det=Gmat[0][0]*Gmat[1][1]-Gmat[0][1]*Gmat[1][0]
assert 0 not in det
assert all(a.is_finite()for a in (*Rold,*Trow,*P2,*Srow))
print("true four/six predecessor frames, actual live raw p2/t/r innovation coefficients, and independent original D_s,D_u on V")
