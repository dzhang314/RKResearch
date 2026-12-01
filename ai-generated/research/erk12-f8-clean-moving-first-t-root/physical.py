"""Bind actual first shared t including its nonzero old twin split, not an adjoint fit."""
from verify import aQ,box,di,Pi,R,A,shape,cf
from flint import arb
from math import prod
o,z=arb(1),arb(0)
tau,t,g,k,beta,Ts,Tu=shape
s,u=aQ(1,2),box[0]
p=A[0];a,b=R[0]/p,R[1]/p
x=b*(b-a)/(a*(2-3*a))
da=-a*a/2;db=a*x-b*b/2
assert all(0 not in v for v in (x,da,db,a-b,3*a-2,3*b-2))
def solve(A,b):
    M=[list(r)+[y]for r,y in zip(A,b)]
    for j in range(len(A)):
        k=next(k for k in range(j,len(A)) if 0 not in M[k][j])
        M[j],M[k]=M[k],M[j]
        q=M[j][j];M[j]=[r/q for r in M[j]]
        for i in range(len(A)):
            if i!=j:
                q=M[i][j];M[i]=[a-q*b for a,b in zip(M[i],M[j])]
    return [x[-1]for x in M]
old=[z,a,b,o];d=[z,da,db,z]
ro=solve([[o]*3,old[:3],[x*x for x in old[:3]]],[o,o/2,o/3])
assert 0 in sum(r*d for r,d in zip(ro,d[:3]))
assert all(0 not in f for f in ro[1:])
raw4=[[o]*4,old,[y*y for y in old],d]
srow=solve(raw4,[s,s*s/2,s**3/3,z])
urow=solve(raw4,[u-beta,u*u/2-beta*s,u**3/3-beta*s*s,z])
prow=solve(raw4,[1-g-k,o/2-g*s-k*u,o/3-g*s*s-k*u*u,z])
h=[prow[3],srow[3],urow[3]]
d_t=di[0]*cf[0]*(tau-t)/(cf[3]*(tau-1))
P_t=(Pi[0]*cf[0]*(s-t)+Pi[1]*cf[1]*(t-1))/(cf[3]*(s-1))
assert 0 not in Pi[0]*d_t-P_t*di[0]
p1_pure,p1_dirty=o/4,-o/6
phi_pivot=None
Y0=[o,s,u]
weights=[cf[i]/cf[3]*prod((t-y)/(x-y)for j,y in enumerate(Y0)if j!=i)for i,x in enumerate(Y0)]
for deg in (1,2):
    x,y=solve([[Pi[0],di[0]],[P_t,d_t]],[o,t**deg])
    CH=1-p1_pure*x-p1_dirty*y
    if 0 not in CH:
        phi_pivot=CH,deg,x,y
        break
assert phi_pivot is not None
CH,deg,x,y=phi_pivot
ds=s**deg-Pi[1]*x-di[1]*y
du=u**deg-Pi[2]*x-di[2]*y
Ts0=[-o/(deg+1)+g*ds+k*du,-s**(deg+1)/(deg+1),-u**(deg+1)/(deg+1)+beta*ds]
Tt=-t**(deg+1)/(deg+1)+Ts*ds+Tu*du
latent=(sum(w*(T+h*CH)for w,T,h in zip(weights,Ts0,h))-Tt)/(2*CH)
assert 0 not in latent
A0=-a*(3*b-2)/2
ta,tb=solve([[da,db],[a*da,b*db]],[z,A0*d_t])
q=t*t/2-ta*a-tb*b-Ts*s-Tu*u
q1,q2=q/2+latent,q/2-latent
origin=t-ta-tb-q1-q2-Ts-Tu
row=[origin,ta,tb,q1,q2,Ts,Tu]
assert all(0 not in v for v in row)
assert 0 in sum(row)-t
assert all(a.is_finite()for a in (x,*ro,*srow,*urow,*prow,*row))
print("actual old frame and strict own-column t construction: true visible latent direction paid by a nonzero real split")
