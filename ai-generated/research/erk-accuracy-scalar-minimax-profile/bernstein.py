"""Rigorous binary64 interval Bernstein branch-and-bound on derivative cube.

Every array elementary operation is enclosed by nextafter; source rational
endpoints are explicitly checked against their binary64 conversion.
High derivative variables are eliminated exactly before bounding.
"""
import math,itertools,heapq
from functools import cache
from fractions import Fraction
import numpy as np
from scalar_profile import Q,cv,endpoints,from_endpoints
from flint import arb

def flo(q,d):
    x=float(Fraction(str(q)))
    assert math.isfinite(x)
    if d<0:
        while Q(x)>Q(q):x=np.nextafter(x,-np.inf).item()
    else:
        while Q(x)<Q(q):x=np.nextafter(x,np.inf).item()
    return x

def I(q):
    l,h=endpoints(q);return flo(l,-1),flo(h,1)

def downward(x):return np.nextafter(x,-np.inf)
def upward(x):return np.nextafter(x,np.inf)
def plus(X,Y):return downward(X[0]+Y[0]),upward(X[1]+Y[1])
def mult(X,Y):
    p=[x*y for x in X for y in Y]
    return downward(np.minimum.reduce(p)),upward(np.maximum.reduce(p))
def mid(X,Y):
    l,h=plus(X,Y)
    return downward(l*.5),upward(h*.5)
def cube_max(X):
    l,h=X;U=np.maximum(abs(l),abs(h));z=U[0].copy()
    for u in U[1:]:z=upward(z+u)
    return float(z.max())

@cache
def bern(N,m,lo,hi):
    """Univariate monomial in Bernstein degree N on [lo,hi]."""
    c=[]
    for j in range(N+1):
        z=sum(Q(math.comb(m,r)*math.comb(j,r),math.comb(N,r))*lo**(m-r)*(hi-lo)**r for r in range(min(j,m)+1))
        c.append(I(z))
    return tuple(np.array(v,dtype=np.float64)for v in zip(*c))

def blocks(R,p):
    d=p//2;B=[{}for _ in range(1+p-d)]
    for m,c in R.items():
        v=tuple(k for k in m if k>d);assert len(v)<=1
        k=(v[0]-d)if v else 0;B[k][tuple(m0 for m0 in m if m0<=d)]=c
    return B

def initial(R,p):
    d=p//2;B=blocks(R,p);N=[max([0]+[m.count(k)for r in B for m in r])for k in range(1,d+1)]
    shape=tuple(v+1 for v in N);L=[];U=[]
    for r in B:
        lo=np.zeros(shape);hi=np.zeros(shape)
        for m,c in r.items():
            Z=tuple(np.array(v)for v in I(c))
            for k in range(1,d+1):
                a,b=bern(N[k-1],m.count(k),Q(0)if k==1 else Q(-1),Q(1))
                Z=mult(tuple(np.expand_dims(z,-1)for z in Z),(a,b))
            lo,hi=plus((lo,hi),Z)
        L.append(lo);U.append(hi)
    return (np.stack(L),np.stack(U)),N

def split(X,axis):
    l,h=(np.moveaxis(v,axis+1,0)for v in X);n=l.shape[0]-1
    YL=[l[0]];YU=[h[0]];ZL=[l[-1]];ZU=[h[-1]]
    for _ in range(n):
        l,h=mid((l[:-1],h[:-1]),(l[1:],h[1:]))
        YL.append(l[0]);YU.append(h[0]);ZL.append(l[-1]);ZU.append(h[-1])
    def back(v):return np.moveaxis(np.stack(v),0,axis+1)
    return (back(YL),back(YU)),(back(ZL[::-1]),back(ZU[::-1]))

def corner(X,bounds,N):
    L,H=X;best=-1;pt=None
    for ends in itertools.product((0,1),repeat=len(N)):
        ix=(slice(None),)+tuple(d*j for d,j in zip(N,ends))
        a,b=L[ix],H[ix];v=np.where((a>0)|(b<0),np.minimum(abs(a),abs(b)),0.)
        z=0.
        for x in v:z=float(downward(z+x))
        z=max(0.,z)
        if z>best:
            best=z;pt=tuple(bounds[k][j]for k,j in enumerate(ends))
    return best,pt

def point_value(B,pt):
    # The low-coordinate point is exact dyadic; optimize high coordinates
    # analytically by sign alignment.  Explicit ball verification, independent
    # of the Bernstein corner evaluation.
    u=tuple(Q(x)for x in pt);s=arb(0)
    for r in B:
        v=sum((cv(c)if not isinstance(c,arb)else c)*cv(math.prod((u[k-1]for k in m),start=Q(1)))for m,c in r.items())
        s+=abs(v)
    return s

def max_scalar(R,p,V,mask,L,tol=1e-7,max_nodes=2048):
    interval=isinstance(L,arb)
    parity_upper=(L+V)/2
    vlo=I(V)[0];up=I(parity_upper)[1]
    B=blocks(R,p);pt=tuple(1. if k==1 or not(mask>>(k-2)&1) else -1. for k in range(1,p//2+1))
    best=I(point_value(B,pt))[0];best=max(best,0.)
    assert I(point_value(B,pt))[1]>=vlo-1e-12*max(abs(vlo),1e-300)
    result={'parityUpper':up,'verticesLower':vlo,'nodes':0,'resolved':True}
    # At p=1 all variables are high. The root point is the exact answer.
    if p//2==0 or(up-best)<=tol*max(up,1e-300):
        result.update(lower=best,upper=up,lowPoint=list(pt));return result
    X,N=initial(R,p)
    bounds=tuple((0.,1.)if k==1 else(-1.,1.)for k in range(1,len(N)+1))
    ub=min(up,cube_max(X));v,r=corner(X,bounds,N)
    if v>best:best,pt=v,r
    heap=[(-ub,0,X,bounds)];serial=1;done=best
    for _ in range(max_nodes):
        if not heap or -heap[0][0]-best<=tol*max(-heap[0][0],1e-300):break
        neg,_,X,bounds=heapq.heappop(heap);ub=-neg
        if ub<=best:done=max(done,ub);continue
        axes=[k for k,n in enumerate(N)if n and sum(bounds[k])/2 not in bounds[k]]
        if not axes:done=max(done,ub);continue
        # Choose the maximal control-point variation to avoid wasting splits
        # on inactive derivatives; choice only affects cost, not the bound.
        ax=max(axes,key=lambda k:float(np.max(np.abs(np.diff((X[0]+X[1])*.5,axis=k+1)))))
        Y,Z=split(X,ax);a,b=bounds[ax];m=(a+b)*.5
        assert Q(m)==(Q(a)+Q(b))/2
        for W,new in ((Y,(a,m)),(Z,(m,b))):
            bb=(*bounds[:ax],new,*bounds[ax+1:])
            low,q=corner(W,bb,N)
            if low>best:best,pt=low,q
            u=min(ub,cube_max(W))
            # Preserve a certified bound for discarded boxes.
            if u<=best+tol*max(best,1e-300):done=max(done,u)
            else:
                heapq.heappush(heap,(-u,serial,W,bb));serial+=1
        result['nodes']+=1
        # Cap memory: all open boxes remain represented by their upper bounds.
        if len(heap)>min(256,max(16,(128*1024**2)//(X[0].nbytes*2))):break
    u=max(best,done,(-heap[0][0])if heap else 0.)
    # Independent witness check (using the original polynomial balls).
    w=point_value(B,pt);wlo,whi=I(w)
    assert whi>=best
    best=max(0.,wlo)
    assert u>=best
    result.update(lower=best,upper=u,lowPoint=list(pt),resolved=(u-best)<=tol*max(u,1e-300),openBoxes=len(heap),bernsteinDegree=N)
    return result
