"""The original independent real mesh equations in three variables."""
from math import prod

G=[
 [1],
 [-1,2],
 [1,-5,5],
 [-1,9,-21,14],
 [1,-14,56,-84,42],
 [-1,20,-120,300,-330,132],
 [1,-27,225,-825,1485,-1287,429],
]
def ev(P,x):
    r=0
    for a in P[::-1]:
        r=r*x+a
    return r
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c
def lag(x,y):
    L=[]
    for i,a in enumerate(x):
        b=[y[i]]
        for j,z in enumerate(x):
            if j!=i:b=mul(b,[-z/(a-z),1/(a-z)])
        L.append(b)
    return list(map(sum,zip(*L)))

def data(F,u,r,p):
    s,a=F(2,5),F(3,5)
    wr=[F(0),F(1)]
    z,o=wr
    I=[s/2,-(1+s)/3,F(1,4)]
    V=[z,s/6,-(1+s)/12,F(1,20)]
    fi=lambda y:y*y*ev(I,y)
    fv=lambda y:y*y*ev(V,y)
    N=lag([o,s],[fi(o),a*fi(s)])
    def rat(y):return ev(N,y)/fi(y)
    b=rat(u)
    T=lag([o,s,u],[fv(o),a*fv(s),b*fv(u)])
    R=[x-v for x,v in zip(mul(N,V),mul(I,T))]
    t=-R[3]/R[4]-1-s-u
    g=rat(t);d=ev(T,r)/fv(r)
    labs=[o,s,u,t,r]
    ratios=[o,a,b,g,d]
    w=[g/prod(x-y for i,y in enumerate(labs)if i!=j)for j,(x,g) in enumerate(zip(labs,ratios))]
    A=[sum(c*ev(g,p*y)for c,y in zip(w,labs))for g in G]
    W=[z]*4
    for j in range(4):
        for i,c in enumerate(G[j]):
            W[i]-=(2*j+3)*(j+1)*(j+2)*A[j]*c
    W=[v/W[-1]for v in W]
    return A[4:],dict(s=s,t=t,labels=labs,ratios=ratios,N=N,T=T,W=W,
                      alias=fi(r)-ev(N,r)/d,f_t=g*fv(t)-ev(T,t),ftap=fi(t)*g-ev(N,t),C=R)
