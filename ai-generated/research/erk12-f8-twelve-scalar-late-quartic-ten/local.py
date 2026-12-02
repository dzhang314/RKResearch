"""Original low-stage equations with same scalar clock and unequal reverse receiving rows."""
from hashlib import sha256
from pathlib import Path
from os import environ
import sys
base=Path(environ.get('RK_RESEARCH_DIR',str(Path(__file__).resolve().parent.parent)))
src=base/'erk12-f8-twelve-scalar-degreefive-eleven'
assert sha256((src/'kernel.py').read_bytes()).hexdigest()=='da62cf2281122e6885a635b75d8d5a0ad85164797ab36db84f5299f4e153da36'
sys.path.insert(0,str(src))
from kernel import *


def selected(A,Q):
    n=len(A[0])
    for I in combinations(range(len(A)),n):
        try:
            solve([A[i] for i in I],[Q(0)]*n)
            return I
        except (ZeroDivisionError,ValueError,OverflowError):
            pass
    raise ValueError('actual donor rank')


def accepted(A,ix,rhs):
    return solve([A[i] for i in ix],[rhs[i] for i in ix])


def aliases(A,P,Q,audit):
    idx=selected(A,Q)
    out=[]
    for j,col in enumerate(A):
        if j in idx: continue
        ys=solve(list(zip(*(A[i] for i in idx))),col)
        c=[Q(0)]*len(A)
        c[j]=Q(1)
        for i,z in zip(idx,ys):c[i]=-z
        for w in zip(*A):audit(dot(c,w,Q(0)))
        I=[Q(0),Q(0),c[0]/2,c[1]/3,c[2]/4]
        J=[Q(0)]*4
        for u,p in zip(c,P):
            J=add(J,scale(p,-u),Q(0))
        out.append((I,J))
    return idx,out


def ratio(w,al,Q,live):
    x,y=max([(ev(p,w,Q(0)),ev(q,w,Q(0))) for p,q in al],key=lambda z:abs_bound(z[0]))
    live(x);live(y)
    return y/x

def grade4(params,Q,audit=lambda x:None,live=lambda x:None):
    s,u,t,v,w,hs,hu,ht,gv,k,last=params
    O,Z=Q(1),Q(0)
    D=[(k-O)/2,-k/2]
    DD=lambda y:ev(D,y,Z)
    H=[-O/2,hs,hu,ht]
    c=[DD(y)/h for y,h in zip([O,s,u,t],H)]
    Y=[O,s]
    q=s*s/2+hs
    F=scale([-O,O],-q/(2*hs*(s-O)))
    def Ld(y,h):return h*ev(F,y,Z)
    G=[[],[q],solve([Y,H[:2]],[u*u/2+hu,Ld(u,hu)])]
    Y+=[u]
    E=interp(Y,[(dot(g,[y*y for y in Y],Z)-v**3/3)*d for g,v,d in zip(G,Y,c)],Q)
    live(ev(E,O-O/k,Z))
    G+=[solve([Y,[y*y for y in Y],H[:3]],[t*t/2+ht,t**3/3+ev(E,t,Z)/c[3],Ld(t,ht)])]
    Y+=[t]
    hv=DD(v)/gv
    rhs=[v*v/2+hv,v**3/3+ev(E,v,Z)/gv,Ld(v,hv)]
    A=[Y,[y*y for y in Y],H]
    G+=[solve([row[:3]for row in A],[b-last*row[-1] for row,b in zip(A,rhs)])+[last]]
    c+=[gv];Y+=[v]
    AA=V(Y,c,Q)
    P=[D,E,interp(Y[1:],[(dot(g,AA[2],Z)-y**4/4)*d for g,y,d in zip(G[1:],Y[1:],c[1:])],Q)]
    P+=[interp(Y[1:], [d*dot(g,AA[j],Z)for g,d in zip(G[1:],c[1:])],Q) for j in (3,4,5)]
    for r,y,d in zip(G[1:],Y[1:],c[1:]):
        original(r,AA,P,y,d,Q,audit)
    for z in add(add(scale(P[3],D[0]),scale(P[4],D[1]),Z),scale(mul(D,F,Z),-O),Z):audit(z)
    idx,al=aliases(AA,P,Q,audit)
    assert len(al)==1
    cw=ratio(w,al,Q,live)
    gw=accepted(AA,idx,target(P,w,cw,Q))
    original(gw,AA,P,w,cw,Q,audit)
    Y+=[w];c+=[cw];G+=[gw]
    A=V(Y,c,Q)
    ix=selected(A,Q)
    assert tuple(ix)==tuple(range(6))
    z=-O/4-ev(P[2],O,Z)
    live(z)
    return Y,c,G,P,F,z


def finish4(B,extra,Q,audit=lambda x:None):
    Y,C,G,P,F,z=B
    A=V(Y,C,Q)
    n=len(Y)
    assert n==6
    Y=Y.copy();C=C.copy();G=G.copy()
    for y,c in extra:
         rhs=target(P,y,c,Q)
         g=solve(A,rhs)+[Q(0)]*(len(Y)-n)
         original(g,V(Y,C,Q),P,y,c,Q,audit)
         G.append(g)
         Y.append(y);C.append(c)
    return Y,C,G,P,F,z


def local_audit(K,Q):
    Y,C,G,P,F,z=K
    from itertools import product
    O,Z=Q(1),Q(0)
    n=len(Y)
    y=[Z,*Y]
    U=[[]]+[[t-sum(g,Z),*g]for t,g in zip(Y,G)]
    assert all(sum(g,Z)==t and len(g)==i for i,(g,t) in enumerate(zip(U,y)))
    W={'':([O]*(n+1),O,[Z])}
    for j in range(1,5):
        for w in product("LY",repeat=j):
            w=''.join(w)
            r,c,h=W[w[1:]]
            if w[0]=='Y':out=([a*b for a,b in zip(y,r)],c,[Z,*h])
            else:
                p=[Z]
                for i,a in enumerate(h):
                    if not a:continue
                    assert i<3
                    p=add(p,scale(P[i+3],a),Z)
                if j>1:p=add(p,scale(P[j-2],c),Z)
                out=([dot(g,r,Z)for g in U],c/j,p)
            W[w]=out
            r,c,p=out
            assert not any(p[j:])
            assert r[0]==0
            assert all(r[i+1]==c*t**j+ev(p,t,Z)/g for i,(t,g) in enumerate(zip(Y,C))if i)
            if j<=3:assert r[1]==c+ev(p,O,Z)
    # The last extra row is the scalar at Y=1; actually shares through grade 3 only.
    assert Y[0]==Y[-1]==1 and C[0]==C[-1]==1
    assert all(v[0][1]==v[0][-1] for w,v in W.items() if len(w)<=3)
    assert W['LYYY'][0][1]-W['LYYY'][0][-1]==z and z
    return len(W),z
