"""Actual independent order-eleven closure with the permitted degree-five envelope."""
from growth_geo import *

def alias5(y,gamma,K):
    A=V(y,gamma,True); ix=cho(A,K)
    n=len(A); rows=list(map(list,zip(*(A[j] for j in ix))))
    out=[]
    for j,r in enumerate(A):
        if j in ix:continue
        v=[K.zero]*n;v[j]=K.one
        for i,c in zip(ix,gauss(rows,r)):v[i]=-c
        assert all(not dot(v,col,K)for col in zip(*A))
        I=trim([K.zero,K.zero,v[0]/2,v[1]/3,v[2]/4,v[6]/5])
        J=interpolation(y[:6],[q*ev(I,x,K)for x,q in zip(y,gamma)],K)
        assert all(not (ev(J,x,K)-q*ev(I,x,K))for x,q in zip(y,gamma))
        out.append((I,J,j))
    return A,ix,out

def base11(K,s,u,t,hs,hu,ht,k,w):
    y,c,G,bb,f=quadruple(K,s,u,t,hs,hu,ht,k)
    A,ix,one=forms(y,c,K)
    if w in [*y,K.zero]:raise ValueError('w collision')
    q=valratio(w,one,K)
    z=tgt(K,bb,w,q)
    row=gauss([A[j]for j in ix],[z[j]for j in ix])
    assert all(not (dot(row,r,K)-v)for r,v in zip(A,z))
    y+=[w];c+=[q];G+=[row]
    V0=V(y,c,True)
    bb=bb+[interpolation(y,[(dot(r,V0[6],K)-x**5/5)*q for r,x,q in zip(G,y,c)],K),
           interpolation(y,[dot(r,V0[7],K)*q for r,q in zip(G,c)],K)]
    _,_,L=alias5(y,c,K)
    assert len(L)==2
    I,J,j=L[0]; P,Q,k=L[1]
    ro=cross(y,I,J,P,Q,K)
    if len(ro)!=3:raise ValueError('x projection not quadratic')
    return ro,(y,c,G,bb,f)

def add(K,B,x):
    y,c,G,bb,f=B
    if x in [*y,K.zero]:raise ValueError('collision')
    A,ix,L=alias5(y,c,K)
    a=valratio(x,L,K)
    z=tgt(K,bb,x,a,True)
    row=gauss([A[i]for i in ix],[z[i]for i in ix])
    assert all(not (dot(row,r,K)-v)for r,v in zip(A,z))
    return [*y,x],[*c,a],[*G,row],bb,f
