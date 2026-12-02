"""Bind both strict receiver rows and the literal old signed bank on the exact root."""
from math import prod
from verify import aQ,ds,ps,shape,cf,coords,free,g_r,rawproj,T0,T1,G0,G1,s,u,t,r,o,z,ev,J,poly,tau,rr
g,k,beta,Ts,Tu=shape[2:]
p=coords[0]
assert 0 not in p
# The actual old mates are separate from r and both are scalar nodes later in reverse chronology.
a,b=free[1]/p,free[2]/p
x=b*(b-a)/(a*(2-3*a))
da=-a*a/2
db=a*x-b*b/2
A0=-a*(3*b-2)/2
assert all(0 not in v for v in (a,b,a-b,3*a-2,3*b-2,x,da,db,A0))
assert all(0 not in t-v and 0 not in r-v for v in (z,a,b,o))
assert 0 not in r-t

def solve(A,b):
    M=[list(r)+[y] for r,y in zip(A,b)]
    for j in range(len(A)):
        k=next(k for k in range(j,len(A)) if 0 not in M[k][j])
        M[j],M[k]=M[k],M[j]
        w=M[j][j]
        M[j]=[r/w for r in M[j]]
        for i in range(len(A)):
            if i!=j:
                w=M[i][j]
                M[i]=[a-w*b for a,b in zip(M[i],M[j])]
    return [x[-1] for x in M]

C=[z,a,b,o]
dc=[z,da,db,z]
L0=[[],[a],[b-x,x]]
p1=solve([[o]*3,C[:3],[v*v for v in C[:3]]],[o,o/2,o/3])
assert 0 in sum(v*q for v,q in zip(p1,dc[:3]))
raw4=[[o]*4,C,[v*v for v in C],dc]
srow=solve(raw4,[s,s*s/2,s**3/3,z])
urow=solve(raw4,[u-beta,u*u/2-beta*s,u**3/3-beta*s*s,z])
prow=solve(raw4,[1-g-k,o/2-g*s-k*u,o/3-g*s*s-k*u*u,z])
p2=[2*v-w for v,w in zip(prow,p1+[z])]
assert all(0 not in v for v in (p2[0],p2[1],p2[2],p2[3],g,k,beta))
assert 0 not in ds[0]+o/6
assert 0 not in sum(p1[i]*C[i]*dc[i] for i in range(3))-sum(prow[i]*C[i]*dc[i]for i in range(4))
# Strict quartic control: d and Cd are independent on the genuine two dirty sites; clean 0,1,t,r pay a full cubic decoder.
assert 0 not in da*db*(b-a)
assert 0 not in prod(v-w for i,v in enumerate([z,o,t,r]) for w in [z,o,t,r][:i])
dt=ds[0]*cf[0]*(tau-t)/(cf[3]*(tau-1))
pt=(ps[0]*cf[0]*(s-t)+ps[1]*cf[1]*(t-1))/(cf[3]*(s-1))
dr,pr=[x/g_r for x in rawproj]
assert all(0 not in v for v in (dt,dr,ps[0]*dt-pt*ds[0]))
Z=poly([z,o,s,u])
assert 0 not in ev(Z,t)
alpha=(g_r*J(Z,r)-sum(fi*J(Z,y)*prod((r-w)/(y-w)for j,w in enumerate([o,s,u])if j!=i)
                         for i,(fi,y) in enumerate(zip(cf,[o,s,u]))))/(g_r*ev(Z,t))
assert alpha>aQ("2.73") and alpha<aQ("2.74")
assert abs(alpha+G0[0]/(g_r*G1[0]))<aQ("1e-45")
Rs,Ru=[q/g_r+alpha*w for q,w in zip(T0,T1)]
assert 0 not in Rs and 0 not in Ru
assert 0 in G0[1]+alpha*g_r*G1[1]
F=None
for m in (1,2):
    x,y=solve([[ps[0],ds[0]],[pt,dt]],[o,t**m])
    ch=o-x/4+y/6
    if 0 not in ch:
        F=m,x,y,ch
        break
assert F is not None
m,x,y,ch=F
fs=s**m-ps[1]*x-ds[1]*y
fu=u**m-ps[2]*x-ds[2]*y
ft=t**m-pt*x-dt*y
assert 0 in ft
first=[-o/(m+1)+g*fs+k*fu,-s**(m+1)/(m+1),-u**(m+1)/(m+1)+beta*fs]
oldamp=[prow[3],srow[3],urow[3]]
Y=[o,s,u]

def own_row(v,cv,dv,ss,uu,tt):
    co=[g/cv*prod((v-x)/(y-x) for j,x in enumerate(Y) if j!=i)
        for i,(g,y) in enumerate(zip(cf,Y))]
    actual=-v**(m+1)/(m+1)+ss*fs+uu*fu+tt*ft
    latent=(sum(k*(q+o*ch) for k,q,o in zip(co,first,oldamp))-actual)/(2*ch)
    assert 0 not in latent
    ta,tb=solve([[da,db],[a*da,b*db]],[z,A0*dv])
    qp=v*v/2-ta*a-tb*b-ss*s-uu*u-tt*t
    q1,q2=qp/2+latent,qp/2-latent
    q0=v-ta-tb-q1-q2-ss-uu-tt
    row=[q0,ta,tb,q1,ss,uu,q2]+([tt] if 0 not in tt else [])
    assert all(0 not in a for a in row)
    cx=[z,a,b,o,s,u,o]+([t] if len(row)==8 else [])
    dx=[z,da,db,z,z,z,z]+([z] if len(row)==8 else [])
    for j in range(3):
        assert 0 in sum(k*w**j for k,w in zip(row,cx))-v**(j+1)/(j+1)
    assert 0 in sum(k*w for k,w in zip(row,dx))
    assert 0 in sum(k*w*j for k,w,j in zip(row,cx,dx))-A0*dv
    return row

trow=own_row(t,cf[3],dt,Ts,Tu,z)
rrow=own_row(r,g_r,dr,Rs,Ru,alpha)
assert len(trow)==7 and len(rrow)==8
print("strict original p1,s,u,p2,t,r rows, live genuine t→r tap and two nonzero actual latent splits; true old cubic rank six on four clean decoder sites")
