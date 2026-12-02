"""Three actual new fifth source profiles at the first required r."""
from polys import ar
from math import prod

def build(F,Y,gg,eps,k,ao=None,eta=None):
    z,o=F(0),F(1)
    d=Y[0]
    y=[u/d for u in Y]
    s,u,t,r,a=y[1:6]
    if ao is not None:a=ao
    G=[gg[1]*(u-o)/(gg[i]*(s-o))for i,u in enumerate(y)]
    D=lambda x:x*(x-o)
    B0=lambda x:[x**3/3-x**4/4,x*x/2-x**3/3,z]
    E5=lambda x:x**4/4-x**5/5
    chi=lambda x:x*(x-a)/(1-a)
    Ic=lambda x:(x**3/3-a*x*x/2)/(1-a)
    donors=[[x*D(x),D(x),g]for x,g in zip(y,G)]
    arr=[]
    gamma=[[eps],[],[k]]
    supports=[[1],[],[1],[1,2],[1,2,3]]
    def sumprod(v,w):return sum((a*b for a,b in zip(v,w)),z)
    def lin(M,RHS):
        H=[list(row)+[b]for row,b in zip(M,RHS)]
        for i in range(len(H)):
            d=H[i][i]
            H[i]=[v/d for v in H[i]]
            for j in range(len(H)):
                if i==j:continue
                u=H[j][i];H[j]=[v-u*x for v,x in zip(H[j],H[i])]
        return [r[-1]for r in H]
    lag=lambda j,x,n:prod((x-u)/(Y[j]-u)for i,u in enumerate(Y[:n])if i!=j)
    for i in range(5):
        p=B0(y[i]);d=supports[i]
        if i>=3:
            wanted=[sum(gg[j]*arr[j][k]*lag(j,Y[i],3)for j in range(3))/gg[i]-p[k]for k in range(3)]
            Ws=list(zip(*(donors[j]for j in d)))
            if i!=4 or eta is None:
                rr=lin([row for row in Ws[:len(d)]],wanted[:len(d)])
            else:
                E3=lambda x:prod(x-v for v in (o,s,u))
                shift=lambda k:(eps*gg[0]*lag(0,Y[k],3)+gamma[2][0]*gg[2]*lag(2,Y[k],3))/gg[k]
                cT=[(gamma[3][0]-shift(3))*gg[3]/E3(t), gamma[3][1]*gg[3]/E3(t), z]
                Cg=gg[1]/(s-1)
                kap=-(r-t)*Cg*eta
                rr=[E3(r)/gg[4]*(c0+kap/(G[j]*prod(y[j]-y[k]for k in (1,2,3)if k!=j)))
                    for j,c0 in zip((1,2,3),cT)]
                rr[0]+=shift(4)
            gamma.append(rr)
        arr.append([v+sumprod(gamma[i],[donors[k][j]for k in d])for j,v in enumerate(p)])
    psi=[v[2]for v in arr]
    J=[]
    for i in range(5):
        dd=supports[i];act=gamma[i]
        J.append([E5(y[i])+sumprod(act,[y[j]**2*D(y[j])for j in dd]),
                  sumprod(act,[y[j]*G[j]for j in dd]),
                  eps*Ic(y[i])+sumprod(act,[psi[j]-eps*chi(y[j])for j in dd])])
    rb=[gg[4]*J[4][i]-sum(gg[k]*J[k][i]*lag(k,Y[4],4)for k in range(4))for i in range(3)]
    return rb,dict(arr=arr,psi=psi,gamma=gamma,don=donors,y=y,G=G,vals=J)
