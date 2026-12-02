"""Actual mixed-shape contact-free terminal compatibility after the true sixth."""
from uz_live import equations,ar,gauss
from math import prod

def info(p,r,v,u,A,B,C,F):
    fs0,m=equations(p,r,v,F,u,full=True)
    c=m['c'];mul,lp,nd,ev,ip,J,dv=ar(F)
    z,o=F(0),F(1)
    Y=[*c["ps"],r,A,B,C,v]
    mesh=[*Y,z,o]
    cof=[nd(x for j,x in enumerate(mesh)if i!=j)for i in range(9)]
    co=[J(h)for h in cof]
    xx=[o-y for y in Y];sig,spiv,shape,WW=dual(Y,co,p*u,m['A1'],m['Axi'],F)
    H=[Qh(x)for x in xx]
    k,j,l=5,6,7
    xJ,xL=xx[j],xx[l]
    V=lambda i:[H[i][e+2]-(xJ+xL)*H[i][e+1]+xJ*xL*H[i][e]for e in range(2)]
    hk,hj,hl=V(k),V(j),V(l)
    dt=lambda a,b:a[0]*b[1]-a[1]*b[0]
    det=sig[l]*dt(hj,hk)-sig[k]*dt(hj,hl)-sig[j]*dt(hl,hk)
    out=[*fs0,*[ev(m['W'],y)for y in (A,B,C)],det]
    return out,dict(m=m,c=c,Y=Y,co=co,xx=xx,sig=sig,dpiv=spiv,WW=WW,shape=shape,
                    Hj=H[j],Hl=H[l],K=hk,J=hj,L=hl,xL=xL,det=det)
def Qh(x):
    j=132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
    return [x**(k+3)/(k+3)-x**(k+2)/(k+2)+x*j/((k+2)*(k+3))for k in range(4)]

def dual(Y,co,xi,A1,AZ,F):
    o=F(1)
    P=[prod(y-x for j,x in enumerate(Y)if i!=j)for i,y in enumerate(Y)]
    m=[[sum(y**(i+j)/(y*d*g)for y,d,g in zip(Y,P,co))for j in range(4)]for i in range(4)]
    b=[AZ/A1-xi**i for i in range(4)]
    WW,pivs=gauss(m,b)
    ev=ar(F)[3]
    ss=[(y-1)*ev(WW,y)/g for y,g in zip(Y,co)]
    return ss,pivs,AZ/A1,WW
