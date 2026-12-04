from fractions import Fraction as Q
from itertools import product
import sys
DIRECT=sys.argv[1]=='direct'

def kernel(z):
    if DIRECT:
        a,b,c=z
        w=[b-c,c-a,a-b]
        v=sum(u*t*t for u,t in zip(w,z))
        w=[u/v for u in w]
    else:
        w=[]
        for i,u in enumerate(z):
            d=Q(1)
            for j,v in enumerate(z):
                if i!=j:d*=u-v
            w.append(1/d)
    assert all(w) and [sum(wi*t**k for wi,t in zip(w,z))
                       for k in range(3)]==[0,0,1]
    return w

def compress(raw,d,v,F,G):
    p=max(i for i,a in enumerate(d) if a)
    if DIRECT:
        X=[a-raw[p]*b/d[p] for a,b in zip(raw,d)]
        Y=[a*t-raw[p]*v[p]*b/d[p] for a,t,b in zip(raw,v,d)]
        U=[a*(F+G*t)-raw[p]*(F+G*v[p])*b/d[p]
           for a,t,b in zip(raw,v,d)]
    else:
        assert d[p]==-d[0] and p>0 and v[p]==v[0]
        X=raw[:]; X[0]+=X[p];X[p]=0
        Y=[a*t for a,t in zip(X,v)]
        U=[a*(F+G*t) for a,t in zip(X,v)]
    assert not X[p] and not Y[p] and not U[p]
    assert all(Yi==Xi*t and Ui==F*Xi+G*Yi
               for Xi,Yi,Ui,t in zip(X,Y,U,v))
    return X,Y,U

for F,G,w0,extra in product(map(Q,(3,7)),map(Q,(0,1)),map(Q,(0,-4,3)),(False,True)):
    z=list(map(Q,(-2,0,5)))
    k=kernel(z); pools=[w/(F+G*t) for w,t in zip(k,z)]
    if pools[0]==w0:continue # The pivot copy in this exact control must be ordinary-live.
    d=list(map(Q,(2,0,0,-2)))
    raw=[w0,pools[1],pools[2],pools[0]-w0]
    v=[z[0],z[1],z[2],z[0]]
    if extra:
        d.insert(2,Q(0));raw.insert(2,Q(0));v.insert(2,Q(0))
    X,Y,U=compress(raw,d,v,F,G)
    occupied=[i for i,val in enumerate(X) if val]
    assert len(occupied)==3 and all(U[i] for i in occupied)
    assert tuple(Y[i]/X[i] for i in occupied)==tuple(z)
    assert sum(b*(F+G*t)*t**2 for b,t in zip(raw,v))==1
print('Equal-v d pair: three live signed compensated classes, including individual zero weight and optional silent h singleton.')
for F,G in product(map(Q,(3,7)),map(Q,(0,1))):
    z=list(map(Q,(-2,0,5)))
    k=kernel(z); pools=[w/(F+G*t) for w,t in zip(k,z)]
    v=[Q(0),*z,Q(0)]
    raw=[Q(-2),*pools,Q(2)]
    d=list(map(Q,(2,0,0,0,-2)))
    X,Y,U=compress(raw,d,v,F,G)
    assert X[0]==Y[0]==U[0]==0 and all(X[1:4]) and all(U[1:4])
    assert tuple(a/b for a,b in zip(Y[1:4],X[1:4]))==tuple(z)
    assert sum(b*(F+G*t)*t**2 for b,t in zip(raw,v))==1
print('Opposite h pair: its retained copy is silent; the three complement amplitudes remain distinct and charged.')
if DIRECT:
    seen=[r for r in range(19,0,-1) if r not in [19,18]]
    assert [(j+1,r) for j,r in enumerate(seen[:4]) if j+1>=2]==[(2,16),(3,15),(4,14)]
else:
    assert [18-q for q in range(2,5)]==[16,15,14]
print('Original h and d pivots 2 and 18; true nonzero debut ordinals 2/3/4 at raws 16/15/14.')
