"""Exact literal chronological tail and polynomial operations."""
from functools import reduce

def trim(a):
    a=list(a)
    while len(a)>1 and not a[-1]:a.pop()
    return a

def val(f,z):
    r=f[-1]*0
    for c in reversed(f):r=r*z+c
    return r

def add(a,b):
    z=a[0]*0
    n=max(len(a),len(b));return trim([u+v for u,v in zip(a+[z]*(n-len(a)),b+[z]*(n-len(b)))])
def mul(a,b):
    r=[a[0]*0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):r[i+j]+=x*y
    return trim(r)
def scl(a,x):return trim([v*x for v in a])
def sub(a,b):return add(a,scl(b,-1))
def proots(xs,z,o):
    return reduce(mul,([-x,o]for x in xs),[o])
def strip(f,r):
    if len(f)==1:return [f[0]*0],f[0]
    q=[f[0]*0]*(len(f)-1)
    q[-1]=f[-1]
    for i in reversed(range(len(q)-1)):q[i]=f[i+1]+r*q[i+1]
    return trim(q),f[0]+r*q[0]
def complete(ps):
    a,b=ps[0];z=a*0;o=z+1
    q=[z]
    for i,(t,u) in enumerate(ps):
        oth=[x for j,(x,_) in enumerate(ps)if j!=i]
        den=prod((t-x for x in oth),o)
        q=add(q,scl(proots(oth,z,o),u/den))
    return q

def prod(xs,s):
    for x in xs:s*=x
    return s
def dot(a,b,z):
    return sum((x*y for x,y in zip(a,b,strict=True)),z)
def solve(A,b):
    M=[list(r)+[v]for r,v in zip(A,b,strict=True)]
    n=len(M)
    for j in range(n):
        q=next((i for i in range(j,n)if M[i][j]),None)
        if q is None:raise ZeroDivisionError("actual feature pivot")
        M[j],M[q]=M[q],M[j]
        p=M[j][j];M[j]=[v/p for v in M[j]]
        for i in range(j+1,n):
            z=M[i][j]
            M[i]=[x-z*y for x,y in zip(M[i],M[j],strict=True)]
    y=[M[0][0]*0]*n
    for j in reversed(range(n)):
        y[j]=M[j][-1]-dot(M[j][j+1:n],y[j+1:],y[j])
    return y

class Tail:
    def __init__(self,z):
        self.z=z;self.o=z+1
        self.T=[];self.W=[];self.B=[]
        self.Q={2:[],3:[],4:[]};self.L={0:[],1:[],2:[]}
    def features(self):
        z,o=self.z,self.o
        fe=[(self.T,[z,z,o/2],[o])]
        for k,v in self.Q.items():
            if len(v)==k:
                fe.append(([t**k for t in self.T],[z]*(k+1)+[o/(k+1)],complete(v)))
        for k,v in self.L.items():
            if len(v)==k+2:
                fe.append(([t**k*w for t,w in zip(self.T,self.W,strict=True)],[z],complete(v)))
        return fe
    def gates(self):
        z,o=self.z,self.o
        fe=self.features();n=len(self.T)
        mat=[r for r,_,_ in fe[:n]]
        out=[]
        for r,p,q in fe[n:]:
            inv=solve(list(zip(*mat)),r)
            for s,(_,N,D) in zip(inv,fe[:n],strict=True):
                p=sub(p,scl(N,s));q=sub(q,scl(D,s))
            out.append((p,q))
        return out
    def push(self,t,w,check=True):
        z,o=self.z,self.o
        fe=self.features();n=len(self.T)
        u=solve([a for a,_,_ in fe[:n]],[val(p,t)+w*val(q,t)for _,p,q in fe[:n]])if n else []
        if check:
            assert all(dot(r,u,z)==val(p,t)+w*val(q,t)for r,p,q in fe)
        for k,v in self.Q.items():
            if len(v)<k:
                v.append((t,(dot(u,[s**k for s in self.T],z)-t**(k+1)/(k+1))/w))
        for k,v in self.L.items():
            if len(v)<k+2:
                v.append((t,dot(u,[s**k*y for s,y in zip(self.T,self.W)],z)/w))
        self.B.append(u+[t-sum(u,z)])
        self.T.append(t);self.W.append(w)
    def crosses(self):
        g=self.gates()
        (p,q)=g[0]
        for (a,b) in g[1:]:
            f=sub(mul(p,b),mul(a,q))
            for node in [self.z,self.z]+self.T:
                f,r=strip(f,node)
                assert not r
            yield f
    def ratio(self,t):
        for p,q in self.gates():
            B=val(q,t)
            if B:return -val(p,t)/B
        raise ZeroDivisionError("all original ratio denominators vanish")
