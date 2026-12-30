"""Exact and finite-precision checks of slowly varying scalar damping."""
import json
import math
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
import numpy as np

def dot(a,b):return sum(x*y for x,y in zip(a,b))
def mv(A,v):return [dot(row,v) for row in A]
def powers(A,v):
    for _ in range(len(A)):
        yield v
        v=mv(A,v)
def L(A,b,c,q,k):
    coeff=[F(0)]*(2*len(A)-1)
    for j,v in enumerate(powers(A,q)):
        for i,w in enumerate(powers(A,[x**k*y for x,y in zip(c,v)])):
            coeff[i+j]+=dot(b,w)
    while len(coeff)>1 and not coeff[-1]:coeff.pop()
    return coeff
def R(A,b):
    return [F(1)]+[dot(b,v) for v in powers(A,[F(1)]*len(A))]
def value(poly,z):return sum(a*z**i for i,a in enumerate(poly))
def qn(A,c,n):return [a-x**(n+1)/F(n+1) for a,x in zip(mv(A,[x**n for x in c]),c)]
@lru_cache(None)
def trees(n):
    if n==1:return ((),)
    kids=sorted((k,t) for k in range(1,n) for t in trees(k))
    def rec(rem,lo):
        if rem==0:yield ()
        for j in range(lo,len(kids)):
            k,t=kids[j]
            if k>rem:break
            for rest in rec(rem-k,j):yield (t,)+rest
    return tuple(rec(n-1,0))
@lru_cache(None)
def order(t):return 1+sum(map(order,t))
@lru_cache(None)
def factorial(t):return order(t)*math.prod(map(factorial,t))
def verify(A,b,c,p,wso):
    s=len(A)
    assert all(A[i][j]==0 for i in range(s) for j in range(i,s))
    assert c==mv(A,[F(1)]*s)
    @lru_cache(None)
    def phi(t):
        v=[F(1)]*s
        for u in t:v=[a*d for a,d in zip(v,mv(A,phi(u)))]
        return v
    for n in range(1,p+1):
        for t in trees(n):assert factorial(t)*dot(b,phi(t))==1
    for n in range(1,wso):
        assert all(dot(b,v)==0 for v in powers(A,qn(A,c,n)))
def resolvent(A,z,v):
    u=[]
    for i,row in enumerate(A):
        u.append(v[i]+z*dot(row,u))
    return u
def second(A,b,c,q,z):
    u=resolvent(A,z,q)
    u=resolvent(A,z,mv(A,[x*y for x,y in zip(c,u)]))
    u=resolvent(A,z,[x*y for x,y in zip(c,u)])
    return dot(b,u)

panel={}
raw=json.loads(Path(__file__).with_name('wso-panel.json').read_text())
for name,entry in raw.items():
    s,p,wso=map(int,name.split(','))
    A=[[F(x) for x in row] for row in entry['A']]
    b=list(map(F,entry['b'])); c=list(map(F,entry['c']))
    verify(A,b,c,p,wso)
    q=qn(A,c,1)
    for n in range(1,wso):
        assert value(L(A,b,c,qn(A,c,n),1),F(-1))!=0
    l=L(A,b,c,q,1)
    rho=value(R(A,b),F(-1))
    # All seven are stable on [-1,-1/2]. Here we check R as an
    # exponential truncation and use the alternating bounds in the proof.
    assert R(A,b)==[F(1,math.factorial(k)) for k in range(p+1)]+[F(0)]*(s-p)
    limit=-value(l,F(-1))/(2*(1-rho))
    panel[name]=(A,b,c,q,3,limit)
    print(name,"L1",list(map(str,l)),"endpoint coefficient",str(limit),float(limit),
          "weight l1",float(sum(map(abs,b))))

# Parallel combination with shared origin; output weights only are blended.
A1,b1,c1,_,_,_=panel['8,5,4']; A2,b2,c2,_,_,_=panel['9,5,5']
t=F(65,3); u=1-t
s1,s2=len(A1),len(A2); s=s1+s2-1
A=[list(row)+[F(0)]*(s2-1) for row in A1]
for row in A2[1:]:A.append([row[0]]+[F(0)]*(s1-1)+row[1:])
b=[t*b1[0]+u*b2[0]]+[t*x for x in b1[1:]]+[u*x for x in b2[1:]]
c=c1+c2[1:]; q=qn(A,c,1)
verify(A,b,c,5,4)
assert R(A,b)==[F(1,math.factorial(k)) for k in range(6)]+[F(0)]*(s-5)
assert L(A,b,c,q,1)==[F(0)]
limit=second(A,b,c,q,F(-1))/(4*(1-value(R(A,b),F(-1))))
assert limit!=0
panel['16,5,4 mix']=(A,b,c,q,4,limit)
print('mix limit',str(limit),float(limit),'weight l1',float(sum(map(abs,b))))

def transfer(A,b,q,D,e,h):
    E=[]
    for i,row in enumerate(A):
        E.append(e+h*h*q[i]+sum(row[j]*D[j]*E[j] for j in range(i)))
    return e+sum(b[i]*D[i]*E[i] for i in range(len(b)))
def run(entry,N,exact=False):
    A,b,c,q,p,lim=entry
    T=F if exact else float
    A=[list(map(T,row)) for row in A]; b=list(map(T,b))
    c=list(map(T,c)); q=list(map(T,q))
    h=T(1)/N;e=T(0);y=T(0);maxgain=T(0)
    for n in range(N):
        t=n*h
        D=[-(1+t+h*x)/2 for x in c]
        maxgain=max(maxgain,abs(transfer(A,b,[T(0)]*len(b),D,T(1),h)))
        e=transfer(A,b,q,D,e,h)
        if exact:
            K=[]
            for i,row in enumerate(A):
                ti=t+h*c[i];Y=y+dot(row,K)
                K.append(h*ti+D[i]*(Y-ti*ti/2))
            y+=dot(b,K)
            assert y-(t+h)**2/2==e
    return e,maxgain
# Exact polynomial transfer for affine D=zI+wC; evaluate the
# cancellation-free polynomial for smooth convergence references.
from collections import defaultdict
def polynomial_transfer(A,b,c,v,scalar):
    U=[];out=defaultdict(F);out[0,0]=scalar
    for i,row in enumerate(A):
        E=defaultdict(F);E[0,0]=v[i]
        for j,d in enumerate(row[:i]):
            if not d:continue
            for key,a in U[j].items():E[key]+=d*a
        D=defaultdict(F)
        for (r,k),a in E.items():
            D[r+1,k]+=a
            D[r,k+1]+=a*c[i]
        U.append({key:a for key,a in D.items() if a})
        for key,a in U[-1].items():out[key]+=b[i]*a
    return {key:a for key,a in out.items() if a}
refs={}
for name,entry in panel.items():
    A,b,c,q,p,lim=entry
    f=polynomial_transfer(A,b,c,q,F(0))
    g=polynomial_transfer(A,b,c,[F(1)]*len(b),F(1))
    assert all(k>=1 for r,k in f)
    assert {r:a for (r,k),a in f.items() if k==1}=={r:a for r,a in enumerate(L(A,b,c,q,1)) if a}
    if p==4:
        assert all(k>=2 for r,k in f)
        assert sum(a*(-1)**r for (r,k),a in f.items() if k==2)==second(A,b,c,q,F(-1))
    refs[name]=f,g
def reference(name,N,exact=False):
    T=F if exact else float
    f,g=refs[name]
    f=[(r,k,T(a)) for (r,k),a in f.items()]
    g=[(r,k,T(a)) for (r,k),a in g.items()]
    h=T(1)/N;w=-h/2;e=T(0);maxgain=T(0)
    for n in range(N):
        z=-(1+n*h)/2
        gain=sum(a*z**r*w**k for r,k,a in g)
        e=gain*e+h*h*sum(a*z**r*w**k for r,k,a in f)
        maxgain=max(maxgain,abs(gain))
    return e,maxgain
for name,entry in panel.items():
    for N in (4,8):
        assert run(entry,N,True)==reference(name,N,True)
    e,g=reference(name,8192)
    p,lim=entry[-2:]
    assert g<1 and abs(float(e)*8192**p-float(lim))<0.002*abs(float(lim))+1e-7
    print(name,"scaled limit replay",e*8192**p,"max gain",g)

def direct_float(entry,N,dtype,signed=False):
    A,b,c,*_=entry
    a=np.asarray(A,dtype=dtype); b=np.asarray(b,dtype=dtype); c=np.asarray(c,dtype=dtype)
    h=dtype(1/N);y=dtype(0);half=dtype(.5);one=dtype(1)
    # fixed operation order, no matrix-vector BLAS or FMA
    for n in range(N):
        t=dtype(n)*h;K=[]
        for i,row in enumerate(a):
            ti=t+h*c[i];inc=dtype(0)
            for j,k in enumerate(K):inc+=row[j]*k
            Y=y+inc
            K.append(h*ti-((one+ti)*half)*(Y-ti*ti*half))
        inc=dtype(0)
        for bi,ki in zip(b,K):inc+=bi*ki
        y+=inc
    return float(y)-.5 if signed else abs(float(y)-.5)
for name in ('8,5,4','9,5,5','16,5,4 mix'):
    for N in (16,64,256,1024):
        entry=panel[name]
        err=abs(reference(name,N)[0])
        print("precision",name,N,err,direct_float(entry,N,np.float32),direct_float(entry,N,np.float64))

def rounded_exact(entry,N,dtype):
    A,b,c,*_=entry
    Q=lambda x:F(float(dtype(x)))
    a=[[Q(x) for x in row] for row in A];b=list(map(Q,b));c=list(map(Q,c))
    h=F(1,N);y=F(0)
    for n in range(N):
        t=n*h;K=[]
        for i,row in enumerate(a):
            ti=t+h*c[i];Y=y+dot(row,K)
            K.append(h*ti-(1+ti)/2*(Y-ti*ti/2))
        y+=dot(b,K)
    return y-F(1,2)
for name in ('8,5,4','9,5,5','16,5,4 mix'):
    for dtype in (np.float32,np.float64):
        N=16
        exact_rounded=rounded_exact(panel[name],N,dtype)
        ideal=reference(name,N,exact=True)[0]
        print("storage, arithmetic",name,dtype.__name__,float(exact_rounded-ideal),
              direct_float(panel[name],N,dtype,signed=True)-float(exact_rounded))
