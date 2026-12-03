"""Original ten gates for a moved old bank; chosen B4 belongs to the true low plane."""
from geometry import *
def lowbasis(Fix,w,Q4):
    O=Q4[-1];Z=O*0
    wt=[x*val(Q4,c) for x,c in zip(w,Fix,strict=True)]
    R=[[wt[i]*Fix[i]**j for i in (2,3,4)]for j in range(3)]
    out=[]
    for i in (0,1):
        v=solve3(R,[-wt[i]*Fix[i]**j for j in range(3)])
        E=[Z,Z]+v;E[i]=O
        out.append(eval_basis(Fix,E,O))
    return out
def system(Fix,w,J5,xy,tau,sigma):
    r,u,x,y,h,th,q0,q1,q2,q3=xy
    O=th*0+1;Z=th*0;old=[r,u,x,y,h];T=[O,-O]
    Q4=[q0,q1,q2,q3,O]
    f0,f1=lowbasis(Fix,w,Q4)
    B4=add(sc(f0,tau),sc(f1,sigma))
    G=poly([Z,O,u/r],O)
    Ps=[[Z]*i+G for i in range(3)]
    D=[[r*I(p,c/r)for p in Ps]for c in old[:3]]
    ls=[[Z]+v for v in (f0,f1)]
    src=[mul(G,solve3(D,[val(L,c)for c in old[:3]]))for L in ls]
    F,B,q,W=guards(th)
    Hd=[val(p,F)-W*val(p,B)for p in src]
    e0=[r*I(p,y/r)-val(L,y)for p,L in zip(src,ls,strict=True)]
    ex=[val(p,x/r)for p in src];ey=[val(p,y/r)for p in src]
    S=poly([Z]+old[:4],O);K=mul(S,[-h,O]);dh=val(S,h)
    H=sc(add(primitive(S),sc(K,-O/6))[:-1],O/dh)
    WH=[w*val(Q4,c)*val(H[1:],c)for w,c in zip(w,Fix,strict=True)]
    gates=[val(add(J5,B4),c)for c in old]+Hd+[det2(e0,ex),sum(WH),dot(WH,Fix)]
    return gates,dict(Q4=Q4,L=ls,src=src,high=H,K6=K,K5=S,t=th,det=det2(ex,ey),xy=xy,
                      pmat=D,ex=ex,ey=ey,e0=e0,B4=B4,Fix=Fix,gauss=w,J5=J5)
