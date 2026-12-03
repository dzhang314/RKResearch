"""Nine literal old equations at the exceptional affine slope and two physical contacts."""
import prerequisite
from geometry import *
from moving import lowbasis
from high import high_tri
def system(Fix,w,J5,u0):
    R,a,G,h,y,theta,r,u,x=u0
    O=R*0+1;Z=R*0
    beta=-O
    hi,TQ,amp=high_tri(R,a,beta,G,O)
    Q4=[Z]
    for j,c0 in enumerate(TQ):Q4=add(Q4,sc(poly([O]*j,O),c0*(-1)**j))
    f0,f1=lowbasis(Fix,w,Q4)
    fH,gH=[val(F,h)for F in (f0,f1)]
    fY,gY=[val(F,y)for F in (f0,f1)]
    d=fH*gY-fY*gH
    H=val(J5,h);Y=val(J5,y)
    tau=(gH*Y-H*gY)/d
    sigma=(H*fY-Y*fH)/d
    B4=add(sc(f0,tau),sc(f1,sigma))
    U5=add(J5,B4);old=[r,u,x,y,h]
    P2=poly([Z,O,u/r],O)
    P=[[r*I([Z]*i+P2,c/r)for i in range(3)]for c in (r,u,x)]
    L=[[Z]+F for F in (f0,f1)]
    src=[mul(P2,solve3(P,[val(p,c)for c in (r,u,x)]))for p in L]
    fr,bo,q,w0=guards(theta)
    blind=[val(p,fr)-w0*val(p,bo)for p in src]
    xf,yf=[[val(p,c/r)for p in src]for c in (x,y)]
    yt=[r*I(p,y/r)-val(v,y)for p,v in zip(src,L,strict=True)]
    K5=poly([Z,r,u,x,y],O);K6=mul(K5,[-h,O])
    high=sc(add(primitive(K5),sc(K6,-O/6))[:-1],O/val(K5,h))
    eq=list(hi)+[2-h-y-(R+a),(1-h)*(1-y)+G]+[val(U5,c)for c in (r,u,x)]+blind
    return eq,dict(Q4=Q4,L=L,src=src,high=high,K6=K6,K5=K5,t=theta,det=det2(xf,yf),
                   pmat=P,ex=xf,ey=yf,e0=yt,B4=B4,Fix=Fix,gauss=w,J5=J5,
                   xy=[r,u,x,y,h,theta,*Q4[:-1]],amp=(tau,sigma),init=u0,pivot=d,C=G+R*a)
