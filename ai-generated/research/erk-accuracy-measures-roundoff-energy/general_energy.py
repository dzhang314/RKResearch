#!/usr/bin/env python3
"""Exact first-order independent-relative-noise energy on a benign vector field.
Independent forward dual replay checks backward matrix transfers and small-step limit.
The physical RHS is polynomial; no rounded trajectory experiment here."""
from pathlib import Path
import sys,math
from collections import defaultdict
from energy import Q,load,power2,sparse,measures
def vecadd(a,b):return tuple(x+y for x,y in zip(a,b))
def scl(a,k):return tuple(k*x for x in a)
def matadd(a,b):return tuple(vecadd(x,y)for x,y in zip(a,b))
def smat(a,k):return tuple(scl(x,k)for x in a)
def matmul(A,B):return tuple(tuple(sum(x*y for x,y in zip(a,b))for b in zip(*B))for a in A)
def mv(A,b):return tuple(sum(x*y for x,y in zip(a,b))for a in A)
def norm(v):return sum(a*a for a in v)
def frob(A):return sum(norm(a)for a in A)
def diagfrob(A,v):return sum((x*y)**2 for row in A for x,y in zip(row,v))
I=((Q(1),Q(0)),(Q(0),Q(1)))
def rhs(t,y):
    a,b=y
    return ((1+t)*b-a*a,1-a*b+t*t),((-2*a,1+t),(-b,-a)),(b,2*t)
def stages(T,t,y,h):
    rows,bw=sparse(T);Y=[];F=[];J=[];Ft=[];ts=[]
    for row in rows:
        c=sum(a for _,a in row);ti=t+h*c
        u=tuple(v+h*sum(a*F[j][k]for j,a in row)for k,v in enumerate(y))
        ff,jj,tt=rhs(ti,u);Y.append(u);F.append(ff);J.append(jj);Ft.append(tt);ts.append(ti)
    return rows,bw,Y,F,J,Ft,ts
def vectors(row,F):
    s=(Q(0),Q(0));out=[]
    for k,(j,a)in enumerate(row):
        u=scl(F[j],a)
        if not power2(a):out.append(u)
        s=vecadd(s,u)
        if k:out.append(s)
    return out
def backward(T,t,y,h,oracle=True,clock=True):
    rows,bw,Y,F,J,Ft,ts=stages(T,t,y,h);s=len(Y);b=[Q(0)]*s
    for i,v in bw:b[i]=v
    A=list(map(dict,rows));H=[None]*s;G=[None]*s
    for i in reversed(range(s)):
        X=smat(I,h*b[i])
        for j in range(i+1,s):
            if i in A[j]:X=matadd(X,smat(H[j],h*A[j][i]))
        G[i]=X;H[i]=matmul(X,J[i])
    E=h*h*sum(norm(x)for x in vectors(bw,F))
    for i,row in enumerate(rows):
        E+=h*h*sum(diagfrob(H[i],x)for x in vectors(row,F))
        if row:E+=diagfrob(H[i],Y[i])
        if oracle:E+=diagfrob(G[i],F[i])
        if clock and ts[i]!=t:E+=norm(mv(G[i],scl(Ft[i],ts[i])))
    return E,(rows,bw,Y,F,J,Ft,ts)
def forward(T,t,y,h,oracle=True,clock=True):
    rows,bw=sparse(T);count=0
    # Scalar (value, sparse gradient). Allow derivative variables for each
    # rounded component separately; no random-perturbation approximation.
    def c(x):return (Q(x),{})
    def a(x,y):
        d=defaultdict(lambda:Q(0),x[1])
        for k,v in y[1].items():d[k]+=v
        return (x[0]+y[0],dict(d))
    def m(x,k):return (x[0]*k,{j:v*k for j,v in x[1].items()})
    def prod(x,y):return (x[0]*y[0],a(m(x,y[0]),m(y,x[0]))[1])
    def rnd(x):
        nonlocal count
        d=dict(x[1]);d[count]=x[0];count+=1;return x[0],d
    def dot(row,D):
        z=[c(0),c(0)]
        for k,(j,v)in enumerate(row):
            z0=[m(w,v)for w in D[j]]
            if not power2(v):z0=list(map(rnd,z0))
            z=[a(s,w)for s,w in zip(z,z0)]
            if k:z=list(map(rnd,z))
        return z
    D=[]
    for row in rows:
        co=sum(v for _,v in row);ti=c(t+h*co)
        if clock and co:ti=rnd(ti)
        v=[a(c(x),m(z,h))for x,z in zip(y,dot(row,D))]
        if row:v=list(map(rnd,v))
        x,z=v
        one=c(1)
        f1=a(prod(a(one,ti),z),m(prod(x,x),-1))
        f2=a(a(one,m(prod(x,z),-1)),prod(ti,ti))
        D.append(list(map(rnd,[f1,f2]))if oracle else [f1,f2])
    out=[m(z,h)for z in dot(bw,D)]
    return sum(sum(v*v for v in x[1].values())for x in out)
def abs_dot_energy(row):
    s=Q(0);e=Q(0)
    for k,(_,a)in enumerate(row):
        if not power2(a):e+=a*a
        s+=abs(a)
        if k:e+=s*s
    return float(e)
def majorant(T,t,h,details,oracle=True,clock=True):
    rows,bw,Y,F,J,Ft,ts=details;s=len(Y);L=math.sqrt(max(float(frob(a))for a in J));F0=math.sqrt(max(float(norm(a))for a in F))
    YY=math.sqrt(max(float(norm(a))for a in Y));G=math.sqrt(max(float(norm(a))for a in Ft));TT=max(map(abs,map(float,ts)))
    eta=float(h)*L;chi=L*YY/F0;beta=[0.]*s;b=[0.]*s
    for i,v in bw:b[i]=abs(float(v))
    aa=list(map(dict,rows))
    for i in reversed(range(s)):beta[i]=b[i]+eta*sum(abs(float(aa[j].get(i,0)))*beta[j]for j in range(i+1,s))
    v=abs_dot_energy(bw)+eta**2*sum(beta[i]**2*abs_dot_energy(row)for i,row in enumerate(rows))
    v+=chi**2*sum(beta[i]**2 for i,row in enumerate(rows)if row)
    if oracle:v+=sum(z*z for z in beta)
    if clock:v+=(G*TT/F0)**2*sum(beta[i]**2 for i,a in enumerate(ts)if a!=t)
    return float(h)**2*F0**2*v
def main(base,baseline):
    inv=load(base,baseline);t=Q(1,4);y=(Q(1,3),Q(-1,5));f,J,Ft=rhs(t,y)
    for name in ('Heun','Midpoint','RK2 a=0.01','RK4','Cash-Karp 5','Dormand-Prince 5','Higham-Hall S 5'):
        p,_,T=inv[name];S=measures(T);A,b=T
        time=sum(Q(v)**2 for i,v in enumerate(b)if sum(A[i][:i]))
        err=[]
        for oracle in (False,True):
            for clock in (False,True):
                limit=(S['outputEnergy']+(S['bNorm2Energy']if oracle else 0))*norm(f)+S['stageAddEnergy']*diagfrob(J,y)+(time*norm(scl(Ft,t))if clock else 0)
                for k in (3,7,11,16):
                    h=Q(1,1<<k);v,details=backward(T,t,y,h,oracle,clock);w=forward(T,t,y,h,oracle,clock);assert v==w
                    assert float(v)<=majorant(T,t,h,details,oracle,clock)*(1+1e-12)
                    err.append(float(abs(v/(h*h)-limit)/limit)if limit else 0.)
                assert err[-1]<0.002,(name,err[-1])
        print(name,'backward/forward exact, bound holds, max fine-mesh relative limit discrepancy',max(err[3::4]))
if __name__=='__main__':main(*(Path(x).resolve()for x in sys.argv[1:3]))
