"""The original grade-six debt equations after the exact first-grade-five release."""
from pathlib import Path
import sys
from os import environ
from hashlib import sha256
P=Path(environ.get('RK_RESEARCH_DIR',str(Path(__file__).resolve().parent.parent)))/'erk12-f8-twelve-scalar-late-fifth-eleven'
PINS={'kernel.py': '6f68b638d495a5a835d3e0280af1d6892bd3d5ad5e796282106c1a09db101262', 'bound.py': '40a11dd728e4c1997479b47fa330bf61f1b228946ecd04323a3f43be3a22821e', 'physical.py': 'b961e6bc0b5422aa3cee0167ebf65b4bb0736b604d09c64b73d2a5950f106315', 'centers.json': '43e87fb7b9da641b137d4be2e62594ba4f69424eb90c24553cb49e054048046d'}
for f,d in PINS.items():
    assert sha256((P/f).read_bytes()).hexdigest()==d
sys.path.insert(0,str(P))
from kernel import *


def poles(theta,Q):
    v=theta*(12*theta**2-45*theta+40)/(15*(theta-2)**2)
    x0,x1=v/theta,2/theta
    w=v**3*(3*v**2-15*v+20)/16
    return Q(1)-x0,Q(1)-x1,x0*(x0-1),-w*x1*(x1-1)


def cardinal(T,Q):
    T=[Q(0),Q(1),*T]
    return [sum((s/(i+1) for i,s in enumerate(nodal(T[:j]+T[j+1:],Q))),Q(0))
            for j in range(12)][2:]


def highV(y,g,Q):
    n=len(y)
    return V(y,g,Q,True)+[[z**5 for z in y],[z**4/c for z,c in zip(y,g)],
                           [Q(1)]+[Q(0)]*(n-1)]


def evalint(T,H,x,Q):
    return sum((h*prod((x-z)/(t-z) for j,z in enumerate(T) if i!=j) for i,(t,h) in enumerate(zip(T,H))),Q(0))


def lift_high(K,theta,Q,co=None,perm=(0,1),audit=lambda t:None,
              live=lambda t:None,chosen=None):
    T1 = K['T']
    a = K['a']; O,Z=Q(1),Q(0)
    if co is None:
        g=cardinal(T1,Q); co=[v/g[0] for v in g]
    I=[*range(1,8),8+perm[0],8+perm[1],0]
    T=[T1[i] for i in I]
    c=[co[i] for i in I]
    y=[v/a for v in T]
    H=K['G'][1:]+[K['gy']]
    assert len(H)==7
    F=K['P']
    center=[0]*3
    for i,g0 in enumerate(H):
        W=highV([O,*y[:i]],[O,*c[:i]],Q)
        if i==0:C=[[] for _ in range(3)]
        for j in range(3):
            s=dot(g0,W[j+8],Z)
            if j==0:s-=y[i]**6/6
            C[j].append(c[i]*s)
    p0,p1,u0,u1=poles(theta,Q)
    X=[u0*prod(p0-v for j,v in enumerate(T)if j!=i)+
       u1*prod(p1-v for j,v in enumerate(T)if j!=i)for i,t in enumerate(T)]
    basis=T[:7]
    L=[1/prod(t-u for j,u in enumerate(basis)if j!=i) for i,t in enumerate(basis)]
    dif=dot(X[:7],L,Z)
    live(dif)
    audit(dif-u0*prod(p0-s for s in T[7:])-u1*prod(p1-s for s in T[7:]))
    hn=[dot(e,L,Z)/dif for e in C]
    C=[[r-h*x for r,x in zip(q,X)]for q,h in zip(C,hn)]
    extra=[]
    if chosen is None:chosen=[None,None,None]
    indices=[]
    for i in range(7,10):
        m=i+1
        bank=highV([O,*y[:i]],[O,*c[:i]],Q)
        q=target(F,y[i],c[i],Q)+[(evalint(basis,e,T[i],Q)+h*X[i])/c[i]for e,h in zip(C,hn)]
        q[8]+=y[i]**6/6
        cand=[]
        for J in ([chosen[i-7]] if chosen[i-7] is not None else combinations(range(8,11),m-8)):
            idx=list(range(8))+list(J)
            try:g0=solve([bank[j]for j in idx],[q[j]for j in idx])
            except (AssertionError,ValueError,OverflowError,ZeroDivisionError):continue
            cand.append((max(abs_bound(x)for x in g0),tuple(J),g0))
        if not cand:raise ValueError('high rank')
        cost,J,g0=min(cand,key=lambda e:e[0])
        indices.append(J)
        for j in range(11):
            residual=dot(bank[j],g0,Z)-q[j]
            if j in J or j<8:audit(residual)
            else:
                scale=max(.01,abs_bound(dot(bank[j],g0,Z))+abs_bound(q[j]))
                extra.append((residual,scale))
        H.append(g0)
    return extra,dict(H=H,X=X,contact=(p0,p1,u0,u1),T=T,ratios=c,indices=indices,minor=dif,cv=hn)



def projective8(K,Q,co=None,which=0):
    """Three true first-eight high cofactor columns, no forward parameter."""
    T1=K['T']; a=K['a']; O,Z=Q(1),Q(0)
    if co is None:
        g=cardinal(T1,Q); co=[v/g[0] for v in g]
    I=[*range(1,8),8+which]
    T=[T1[i] for i in I];y=[t/a for t in T];c=[co[i] for i in I]
    G=K['G'][1:]+[K['gy']]
    bank=highV([O,*y[:7]],[O,*c[:7]],Q)
    G.append(solve(bank[:8],target(K['P'],y[7],c[7],Q)))
    h=[[]for _ in range(3)]
    for i,g in enumerate(G):
        A=highV([O,*y[:i]],[O,*c[:i]],Q)
        for j in range(3):
            y0=y[i]**6/6 if j==0 else Z
            h[j].append(c[i]*(dot(A[8+j],g,Z)-y0))
    E=[prod(t-v for j,v in enumerate(T)if j!=i)for i,t in enumerate(T)]
    U=[[sum((r*t**j/d for r,t,d in zip(z,T,E)),Z)for j in range(2)]for z in h]
    return U,h,T,G


def low_first(K,Q,c,j):
    a=K['a'];Y=K['Y'];C=K['C'];P=K['P'];T=K['T'];Z=Q(0)
    W=V(Y,C,Q,True)
    b=target(P,T[j]/a,c[j],Q)
    g=solve(W[:7],b[:7])
    return dot(g,W[7],Z)-b[7]
