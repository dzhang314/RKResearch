"""Physical forward contact, undivided terminal and penultimate equations."""
from math import prod
from itertools import combinations

def add(p,q,Q):
    a=[Q(0)]*max(len(p),len(q))
    for i,v in enumerate(p):a[i]+=v
    for i,v in enumerate(q):a[i]+=v
    return a
def scale(p,v):return [x*v for x in p]
def mul(p,q,Q):
    a=[Q(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):a[i+j]+=x*y
    return a
def nodal(U,Q):
    p=[Q(1)]
    for x in U:p=mul(p,[-x,Q(1)],Q)
    return p
def ev(p,x,Q):
    y=Q(0)
    for v in reversed(p):y=y*x+v
    return y
def I(p,Q):return [Q(0)]+[a/(j+1)for j,a in enumerate(p)]
def J(t):return (((((132*t-330)*t+300)*t-120)*t+20)*t-1)
def contacts(X,Q,guard):
    x,y,r=X; O=Q(1);Z=Q(0)
    for v in (x,y,r,x-y,x-1,y-1,x-2,r-1,J(r)):guard(v)
    W=y**3*(10*x*x-15*x*y+6*y*y)/x**5
    V=(30*x*x*y-20*x*x-60*x*y+45*x+30*y-24)/x**5
    guard(W);guard(V)
    cl=[x,y,O]; m=[O,W,V]; P=nodal(cl,Q)
    terms=[nodal(cl[:i]+cl[i+1:],Q)for i in range(3)]
    raw=[ev(a,t,Q)for a,t in zip(terms,cl)]; dr=[O/(u*v)for u,v in zip(raw,m)]
    B=sum((t*J(t)*k for t,k in zip(cl,dr)),Z);guard(B)
    p=[Z]*3
    for coeff,a,d,t in zip(terms,m,raw,cl):
        p=add(p,scale(coeff,a/(t*d)),Q)
    h=[[Z]+P,[Z,Z]+P,[Z]+p]
    H=[I(f,Q) for f in h]
    lam=[sum((v*ev(a,t,Q)for v,t in zip(dr,cl)),Z)for a in H]
    ff=[B*ev(a,r,Q)-r*J(r)*v for a,v in zip(H,lam)]
    return ff,dict(x=x,y=y,r=r,h=h,H=H,am=m,cl=cl,B=B,lam=lam)

def penultimate(K,Q,guard,check=lambda _:None):
    r=K['r']; h=K['h']; Z=Q(0);O=Q(1)
    hr=[ev(p,r,Q) for p in h];guard(hr[0])
    frees=[add(scale(u,hr[0]),scale(h[0],-v),Q)for u,v in zip(h[1:],hr[1:])]
    Jx=[Z,-O,Q(20),Q(-120),Q(300),Q(-330),Q(132)]
    raw=[]
    for p in frees:
        A=I(p,Q)
        F=add(scale(A,r*J(r)),scale(Jx,-ev(A,r,Q)),Q)
        check(F[0]);u=F[1:]
        q=[Z]*(len(u)-1)
        q[-1]=u[-1]
        for i in range(len(q)-2,-1,-1):q[i]=u[i+1]+r*q[i+1]
        check(u[0]+r*q[0])
        guard(q[-1])
        raw.append(q)
    return raw

def det(A,Q,guard):
    A=[list(row)for row in A];n=len(A);val=lambda x:getattr(x,'value',x)
    out=Q(1)
    for j in range(n):
        k=max(range(j,n),key=lambda k:float(abs(val(A[k][j]))))
        if j!=k:A[j],A[k]=A[k],A[j];out=-out
        p=A[j][j];guard(p);out*=p
        for i in range(j+1,n):
            q=A[i][j]/p
            A[i]=[r-q*s for r,s in zip(A[i],A[j])]
    return out

def resultant(f,g,Q,guard):
    n,m=len(f)-1,len(g)-1
    return det([[Q(0)]*j+list(f)+[Q(0)]*(m-1-j)for j in range(m)]
               +[[Q(0)]*j+list(g)+[Q(0)]*(n-1-j)for j in range(n)],Q,guard)
