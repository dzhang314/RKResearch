"""Original moved-s fifth equations plus both true penultimate H gates."""
from math import prod
from functools import reduce
from general import sys3
def pf(X,Q,mode=None,K=2):
    S0,t0,_v,_u,x0,x1,x2,b=X
    s0,t,buni=S0,t0,b
    o,zero=Q(1),Q(0)
    Q4,N10,liveG,labels,nu,tau,RR,clf=sys3(X[:4],Q,"details")
    Y=list(labels)+[x0,x1,x2]
    p,T,S,v,u,x0,x1,x2=Y
    zS=s0**4/(4*s0**2-3)
    L1=lambda y:3*(s0*s0-zS)*y*y-2*(s0-zS)*y**3
    L4=lambda y:y**5/5-(s0*s0+s0+1)*y**3/3+(s0*s0+s0)*y*y/2
    row0,row1=[L1(y)for y in (o,t,s0)],[L4(y)for y in (o,t,s0)]
    A,B,C=[row0[(i+1)%3]*row1[(i+2)%3]-row0[(i+2)%3]*row1[(i+1)%3]for i in range(3)]
    nn=A+B*nu+C*zS
    F=[A/nn,B/nn,C/nn]
    def PM(A,B):
        C=[zero]*(len(A)+len(B)-1)
        for i,a in enumerate(A):
            for j,b in enumerate(B):C[i+j]=C[i+j]+a*b
        return C
    def pe(A,x):
        r=zero
        for a in reversed(A):r=r*x+a
        return r
    G=[];lam=[];Pprime=[]
    for i,y in enumerate(Y):
        # The eight nonendpoint set and both physical endpoints.
        N=[x for j,x in enumerate(Y)if i!=j]
        dd=reduce(PM,([-x,o]for x in (zero,o,*N)),[o])
        g=sum(a/(j+1)for j,a in enumerate(dd))
        G.append(g)
        Pprime.append(prod(y-x for x in N))
        lam.append(g/(y*(y-1)*Pprime[-1]))
    R=[1/z for z in G]
    M=[[sum(y**(i+j)*R[k]/(y*Pprime[k])for k,y in enumerate(Y))for j in range(3)]for i in range(3)]
    Bs=[sum(F[j]*R[j]*Y[j]**i for j in range(3))for i in range(3)]
    M=[r+[b0]for r,b0 in zip(M,Bs)]
    for j in range(3):
        c=M[j][j]
        M[j]=[x/c for x in M[j]]
        for i in range(3):
            if i!=j:M[i]=[x-M[i][j]*y for x,y in zip(M[i],M[j])]
    w=[r[-1]for r in M]
    ratio=[(y-1)*R[i]*pe(w,y)for i,y in enumerate(Y)]
    gJac=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
    QH=lambda x:[x**(j+3)/(j+3)-x**(j+2)/(j+2)+x*gJac(x)/((j+2)*(j+3))for j in range(4)]
    xphys=[1-y for y in Y]
    j,l=5,6
    HJ=QH(xphys[j]);HL=QH(xphys[l]);Hp=QH(xphys[7])
    V=[a-(ratio[j]/ratio[l])*b for a,b in zip(HJ,HL)]
    VV=[V[k+1]-xphys[l]*V[k]for k in range(3)]
    a=(24-45*buni+20*buni*buni)/(30*(1-buni)**2)
    pp=2*a/buni
    om=pp**3*(3*pp*pp-15*pp+20)/16
    rw=[a*(a-1)*a**j-om*buni*(buni-1)*buni**j for j in range(4)]
    L=[rw[k+1]-xphys[l]*rw[k]for k in range(3)]
    q=[VV[K]*L[i]-VV[i]*L[K]for i in range(3)if i!=K]
    if mode=="details":
        leftover=[a-ratio[7]/ratio[l]*b for a,b in zip(Hp,HL)]
        dd=[leftover,[xphys[5]**j for j in range(4)],[xphys[6]**j for j in range(4)],rw]
        return Y,lam,VV,L,dd,(a,buni,2/buni),ratio,nu,tau,F
    return sys3(X[:4],Q)+[pe(Q4,s0)for s0 in (x0,x1,x2)]+q
