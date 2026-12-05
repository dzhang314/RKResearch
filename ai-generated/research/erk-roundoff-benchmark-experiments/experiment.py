#!/usr/bin/env python3
"""Same-tableau roundoff experiment: exact rational inputs, mpmath reference."""
from fractions import Fraction as F
from functools import reduce
import math, json
from pathlib import Path
import mpmath as mp
import numpy as np

N=64
STEPS=32
H=F(1,8)
mp.mp.dps=75
rng=np.random.default_rng(20261205)
def q(n):return F(n)
def method(rows,b):
    s=len(b)
    return tuple(tuple(q(a) for a in row)+(F(0),)*(s-len(row)) for row in rows),tuple(q(x) for x in b)
def two(a):return method([[],[a]],[1-1/(2*a),1/(2*a)])
def mulpoly(a,b):
    c=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c
def dp(u,alpha=F(1,720)):
    v=240*alpha/(2-5*u); c=[F(0),2*u/3,u,v,F(1,2),F(1)]
    nodes=(0,2,3,4,5); A=[[F(0)]*6 for _ in range(6)];b=[F(0)]*6
    for i in nodes:
        p=[F(1)]; d=F(1)
        for j in nodes:
            if i==j:continue
            p=mulpoly(p,[-c[j],F(1)]);d*=c[i]-c[j]
        b[i]=sum(k/(j+1) for j,k in enumerate(p))/d
    A[1][0]=c[1]; A[2][1]=3*u/4
    A[3][1]=3*v*v*(3*u-2*v)/(4*u*u); A[3][2]=v*v*(v-u)/(u*u)
    A[4][1]=-sum(b[i]*A[i][1]*(1-c[i]) for i in (2,3))/(b[4]*(1-c[4]))
    A[5][1]=-sum(b[i]*A[i][1]*c[i] for i in (2,3,4))/b[5]
    A[5][4]=b[4]*(1-c[4])/b[5]
    for i in (4,5):
        y=c[i]**2/2-A[i][1]*c[1]-A[i][4]*c[4]
        w=c[i]**3/3-A[i][1]*c[1]**2-A[i][4]*c[4]**2
        A[i][3]=(w-u*y)/(v*(v-u)); A[i][2]=(y-v*A[i][3])/u
    for i in range(2,6): A[i][0]=c[i]-sum(A[i])
    return method(A,b)

methods={
    "Euler":method([[]],[1]),
    "Heun":two(F(1)),
    "Midpoint":two(F(1,2)),
    "RK2 a=0.1":two(F(1,10)),
    "RK2 a=0.01":two(F(1,100)),
    "RK2 a=0.001":two(F(1,1000)),
    "RK2 a=0.000001":two(F(1,1000000)),
    "RK2 a=100":two(F(100)),
    "RK4":method([[],[F(1,2)],[0,F(1,2)],[0,0,1]],[F(1,6),F(1,3),F(1,3),F(1,6)]),
    "RK4 3/8":method([[],[F(1,3)],[-F(1,3),1],[1,-1,1]],[F(1,8),F(3,8),F(3,8),F(1,8)]),
    "ERK5 u=0.3":dp(F(3,10)),
    "ERK5 u=10":dp(F(10)),
    "ERK5 u=100":dp(F(100)),
}

def f(name,y):
    x=y[0]
    if name=="decay": return (-11*x,)
    if name=="rotation":
        z=y[1];return (-6*x-5*z,5*x-6*z)
    if name=="nonlinear":return (-x/(1+x*x),)
    raise ValueError(name)

def exact_mp(x):return mp.mpf(x.numerator)/x.denominator
def as_float(x,dtype): return dtype(exact_mp(x).__str__())
def cast_table(tab,t):
    A,b=tab
    cv=exact_mp if t is mp.mpf else lambda x:as_float(x,t)
    return tuple(tuple(cv(a) for a in row) for row in A),tuple(cv(x) for x in b),cv(H)

def step(name,tab,y):
    A,b,h=tab; K=[]
    for i,row in enumerate(A):
        s=[0*y[j] for j in range(len(y))]
        for l in range(i):
            if row[l]==0: continue
            for j in range(len(y)):s[j]=s[j]+row[l]*K[l][j]
        Y=tuple(y[j]+h*s[j] for j in range(len(y)))
        K.append(f(name,Y))
    s=[0*y[j] for j in range(len(y))]
    for i,w in enumerate(b):
        if w==0: continue
        for j in range(len(y)):s[j]=s[j]+w*K[i][j]
    return tuple(y[j]+h*s[j] for j in range(len(y)))

def score(tab,z):
    A,b=tab; A=np.array(A,dtype=float);b=np.array(b,dtype=float); s=len(b)
    Y=np.zeros((s,)+np.shape(z),dtype=complex)
    g=np.zeros_like(Y,dtype=float)
    for i in range(s):
        Y[i]=1+z*sum((A[i,j]*Y[j] for j in range(i)),0)
        g[i]=1+abs(z)*sum((abs(A[i,j]*Y[j]) for j in range(i)),0)
    Q=np.zeros_like(Y)
    for i in range(s-1,-1,-1):
        Q[i]=z*(b[i]+sum((A[j,i]*Q[j] for j in range(i+1,s)),0))
    go=1+abs(z)*sum((abs(b[i]*Y[i]) for i in range(s)),0)
    return go+np.sum(abs(Q)*g,axis=0),np.max(abs(Y),axis=0)

systems=("decay","rotation","nonlinear")
initial={}
for name in systems:
    dims=2 if name=="rotation" else 1
    nums=rng.integers(2**17,2**20,size=(N,dims),endpoint=False)
    if dims==2: nums[:,1]*=rng.choice([-1,1],size=N)
    initial[name]=[tuple(F(int(k),2**20) for k in row) for row in nums.tolist()]
# Every initial coordinate and h is exactly representable in both precisions.
# Reference: high-precision SAME discretization, no analytic truncation error in reported error.
def reference(name,tab,init):
    t=cast_table(tab,mp.mpf)
    trajectories=[]
    for x in init:
        y=tuple(exact_mp(k) for k in x); hist=[]
        for _ in range(STEPS):y=step(name,t,y);hist.append(y)
        trajectories.append(hist)
    return trajectories

def solve_numpy(name,tab,init,t):
    t2=cast_table(tab,t)
    y=tuple(np.array([as_float(x[i],t) for x in init],dtype=t) for i in range(len(init[0])))
    hist=[]
    for _ in range(STEPS):
        y=step(name,t2,y)
        assert all(v.dtype==t for v in y), (name,t,[v.dtype for v in y])
        hist.append(np.stack(y,axis=1))
    return np.stack(hist,axis=1)
def errors(lo,hi,init):
    maxima=[];first=[];last=[]
    for i,row in enumerate(init):
        den=mp.sqrt(sum(exact_mp(x)**2 for x in row))
        norms=[]
        for n in range(STEPS):
            # Conversion from Python double preserves exact float32 and float64 values.
            e=mp.sqrt(sum((mp.mpf(float(v))-r)**2 for v,r in zip(lo[i,n],hi[i][n])))/den
            norms.append(float(e))
        maxima.append(max(norms));first.append(norms[0]);last.append(norms[-1])
    return {k: float(np.median(a)) for k,a in [("first",first),("peak",maxima),("final",last)]}
def run():
    result=[]
    z=-1+np.exp(1j*np.linspace(0,np.pi,60001))
    for name,tab in methods.items():
        sc,pk=score(tab,z)
        entry={"method":name,"diskScore":float(max(sc)),"diskPeak":float(max(pk)),"systems":{}}
        for sys in systems:
            ref=reference(sys,tab,initial[sys])
            pair={}
            for dtype in (np.float32,np.float64):
                obs=solve_numpy(sys,tab,initial[sys],dtype)
                assert np.isfinite(obs).all(),(name,sys,dtype)
                pair[np.dtype(dtype).name]=errors(obs,ref,initial[sys])
            if sys!="nonlinear":
                z0=-11/8 if sys=="decay" else -6/8+5j/8
                g,peak=score(tab,z0); pair["testScore"]=float(g);pair["testPeak"]=float(peak)
            entry["systems"][sys]=pair
        result.append(entry)
        print(name, f"disk={entry['diskScore']:.5g}", " ".join(f"{sys}: {v['float32']['peak']:.3g}/{v['float64']['peak']:.3g}" for sys,v in entry["systems"].items()),flush=True)
    Path(__file__).with_name("results.json").write_text(json.dumps({"seed":20261205,"N":N,"steps":STEPS,"h":str(H),"referenceDigits":mp.mp.dps,"results":result},indent=2)+"\n")
if __name__=="__main__":run()
