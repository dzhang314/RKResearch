"""True shared low rank with first unmatched old/L at grade four."""
from pathlib import Path
from itertools import combinations,product
import sys
from hashlib import sha256
from os import environ
P=Path(environ.get('RK_RESEARCH_DIR',str(Path(__file__).resolve().parent.parent)))
src=P/'erk12-f8-twelve-scalar-degreefive-eleven'
assert sha256((src/'kernel.py').read_bytes()).hexdigest()=='da62cf2281122e6885a635b75d8d5a0ad85164797ab36db84f5299f4e153da36'
sys.path.insert(0,str(src))
from kernel import *


def Vh(Y,H,Q,late=False):
    return [[y**j for y in Y]for j in (1,2,3)]+[H,[y*h for y,h in zip(Y,H)]]


def read(P,y,h,Q):
    r=[h*ev(p,y,Q(0))for p in P]
    for i in range(3):r[i]+=y**(i+2)/(i+2)
    return r


def chosen(A,Q):
    n=len(A[0])
    for c in combinations(range(len(A)),n):
        try:
            solve([A[j]for j in c],[Q(0)]*n)
            return c
        except (ValueError,OverflowError,ZeroDivisionError,AssertionError):pass
    raise ValueError('rank')


def low_o(params,Q,audit=lambda a:None,live=lambda a:None):
    s,u,t,v,w,hs,ht,hw,k=params
    Z,O=Q(0),Q(1)
    if min(abs_bound(x-y)for x,y in combinations([Z,O,s,u,t,v,w],2))==0:
        raise ValueError('exact collisions')
    D=[(k-O)/2,-k/2]
    H0=[-O/2,hs]
    y=[O,s]
    g=s**2/2+hs
    # E,F are fixed by actual old and first scalar measurements.
    E=interp(y,[2*O/3,(g-s**3/3)/hs],Q)
    F=interp(y,[Z,-g/(2*hs)],Q)
    B=[[O,s,-O],[O,s*s,-ev(E,u,Z)],[-O/2,hs,-ev(F,u,Z)]]
    g0,g1,hu=solve(B,[u*u/2,u**3/3,Z])
    live(hu)
    G=[[],[g],[g0,g1]]
    y+=[u];H0+=[hu]
    gz=solve([y,[p*p for p in y],H0],[t*t/2+ht,t**3/3+ht*ev(E,t,Z),ht*ev(F,t,Z)])
    G+=[gz]
    y+=[t];H0+=[ht]
    V=Vh(y,H0,Q)
    C=interp(y[1:],[(dot(g,V[2],Z)-x**4/4)/h for x,h,g in zip(y[1:],H0[1:],G[1:])],Q)
    B=interp(y[1:],[dot(g,V[4],Z)/h for h,g in zip(H0[1:],G[1:])],Q)
    P=[[-Z+O],E,C,F,B]
    for x,h,g in zip(y[1:],H0[1:],G[1:]):
        r=read(P,x,h,Q)
        for a,b in zip(V,r):audit(dot(g,a,Z)-b)
    I=chosen(V,Q)
    j=next(i for i in range(5) if i not in I)
    c=solve(list(zip(*(V[i]for i in I))),V[j])
    nu=[Z]*5;nu[j]=O
    for i,r in zip(I,c):nu[i]=-r
    Ip=[Z,Z,nu[0]/2,nu[1]/3,nu[2]/4]
    J=[Z]*3
    for p,r in zip(P,nu):J=add(J,scale(p,r),Z)
    hv=-ev(Ip,v,Z)/ev(J,v,Z)
    live(hv)
    gv=solve([V[i]for i in I],[read(P,v,hv,Q)[i]for i in I])
    for a,b in zip(V,read(P,v,hv,Q)):audit(dot(gv,a,Z)-b)
    G+=[gv];y+=[v];H0+=[hv]
    V=Vh(y,H0,Q)
    gw=solve(V,read(P,w,hw,Q))
    G+=[gw];y+=[w];H0+=[hw]
    z=-O/4+ev(C,O,Z)/2
    live(z)
    co=[ev(D,x,Z)/h for x,h in zip(y,H0)]
    for q in co:live(q)
    return y,H0,co,G,P,D,z


def fill(B,tail,Q):
    O,Z=Q(1),Q(0)
    y,h,c,G,P,D,z=B
    y=list(y);h=list(h);c=list(c);G=list(G)
    # The earliest five real-valued comparison coordinates already afford all 5 features.
    V=Vh(y[:5],h[:5],Q)
    for x,r in tail:
        v=ev(D,x,Z)/r
        g=solve(V,read(P,x,v,Q))+[Z]*(len(y)-5)
        y.append(x);h.append(v);c.append(r);G.append(g)
    return y,h,c,G,P,D,z


def words(K,Q):
    y,h,c,G,P,D,z=K
    O,Z=Q(1),Q(0)
    raw=[[]]+[[x-sum(g,Z),*g]for x,g in zip(y,G)]
    y0=[Z,*y]
    assert all(len(g)==i and sum(g,Z)==x for i,(g,x)in enumerate(zip(raw,y0)))
    W={'':([O]*len(raw),O,[Z])}
    for n in range(1,5):
        for uu in product('LY',repeat=n):
            w=''.join(uu);r,b,H=W[w[1:]]
            if w[0]=='Y': out=([x*v for x,v in zip(y0,r)],b,[Z,*H])
            else:
                a=[Z]
                for j,q in enumerate(H):
                    if not q:continue
                    assert j<=1
                    a=add(a,scale(P[j+3],q),Z)
                if n>1:a=add(a,scale(P[n-2],b),Z)
                out=([dot(g,r,Z)for g in raw],b/n,a)
            W[w]=out
            r,b,H=out
            assert not any(H[max(0,n-1):])
            assert all(r[j+1]==b*x**n+h0*ev(H,x,Z)for j,(x,h0) in enumerate(zip(y,h))if j)
            if n<=3:
                assert r[1]==r[-1]
    assert y[-1]==1
    assert W['LYYY'][0][1]-W['LYYY'][0][-1]==z and z
    return len(W),z
