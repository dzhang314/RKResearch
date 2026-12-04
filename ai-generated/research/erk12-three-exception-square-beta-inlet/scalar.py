"""Three independent old exception coordinates (d,t,u), exact linear scalar elimination."""
from pathlib import Path
from sys import path
path.insert(0,str(Path(__file__).resolve().parent.parent))
from two_exceptions import *
from math import prod
R5=v.nodes(C0[:5]);d=C0[5]
def dot(a,b):return sum((x*y for x,y in zip(a,b,strict=True)),Z)
def cross(a,b):return [a[(i+1)%3]*b[(i+2)%3]-b[(i+1)%3]*a[(i+2)%3] for i in range(3)]
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def on(x,k=3):return [x**i for i in range(k)]
def addv(*args):return [sum(l,Z)for l in zip(*args,strict=True)]
def neg(a):return sc(a,-1)
def diff(a,b):return addv(a,neg(b))
def rootsder(sites):
    return [prod((c-q for j,q in enumerate(sites)if i!=j),start=O)for i,c in enumerate(sites)]
VU=R5(u)/s
A={m:[fun(m,R5*X**j)+fun(m,G)*VU*u**j for j in range(3)]for m in (2,3,4,5)}
N=cross(A[2],A[3])
def amp(eta,x):
    T=[d,t,u,x];DW=rootsder(T)
    V=[Z,R5(t)/eta,VU,Z]
    M=[[dot(N,on(T[k]))/DW[k]*T[k]**j for k in (0,3)]for j in range(2)]
    bs=[(Z if j==0 else dot(N,A[4])/(5*L))-sum((dot(N,on(T[k]))*V[k]*T[k]**j/DW[k] for k in (1,2)),Z)for j in range(2)]
    V[0],V[3]=sl(M,bs)
    return V,DW
def weave(eta,x):
    V,DW=amp(eta,x)
    T=[d,t,u,x]
    VV=[sum((w*c**j/h for w,c,h in zip(V,T,DW)),Z)for j in range(4)]
    z0=VV[:3];z1=VV[1:];r4=diff(A[4],sc(z1,5*L))
    N3=cross(z0,A[3]);N4=cross(z0,r4)
    k=max(range(3),key=lambda j:abs(mid(N4[j])))
    low=N3[k]/nz(N4[k])
    O3=T[:3];DW3=rootsder(O3)
    w=[sum((vv*c**j/h for vv,c,h in zip(V[:3],O3,DW3)),Z)for j in range(3)]
    high=det(w[:2],A[4][:2])/nz(det(w[:2],addv(A[5][:2],sc(w[1:],L))))
    return low-high,(V,DW,low,high)
def xprescribe(eta,diag=False):
    # Remove x from the d and t/u amplitude equations by subtracting x times first row.
    C=[d,t,u];W0=rootsder(C); vt=R5(t)/eta
    vd=(dot(N,A[4])/(5*L)-dot(N,on(t))*vt/W0[1]-dot(N,on(u))*VU/W0[2])*W0[0]/nz(dot(N,on(d)))
    V3=[vd,vt,VU]
    W=[sum((vv*c**j/dd for vv,c,dd in zip(V3,C,W0)),Z)for j in range(3)]
    lam=det(W[:2],A[4][:2])/nz(det(W[:2],addv(A[5][:2],sc(W[1:],L))))
    D=diff(A[3],sc(diff(A[4],sc(W,5*L)),lam))
    x=(W[0]*D[2]-W[1]*D[1])/nz(W[0]*D[1]-W[1]*D[0])
    Vl,DW=amp(eta,x)
    ck(Vl[0]-vd)
    r,(VB,DW,l,h)=weave(eta,x);ck(r)
    eta_d,dx=R5(d)/nz(vd),R5(x)/nz(Vl[3])
    if diag: print('exact joint scalar x',x.str(15),'old d release',eta_d.str(15),'x release',dx.str(15),'lambda',lam.str(15))
    return x,eta_d,dx,lam,Vl
