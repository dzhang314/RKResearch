"""Degree-preserving rational equations and auxiliary causal test."""
def value(x):return getattr(x,'v',x)
def live(x):
    v=value(x)
    return v>0 or v<0

def solve(M,v):
    n=len(M)
    A=[list(a)+list(z)for a,z in zip(M,v)]
    for j in range(n):
        candidates=[i for i in range(j,n)if live(A[i][j])]
        assert candidates,("square pivot",j)
        k=max(candidates,key=lambda i:abs(float(value(A[i][j]))))
        A[j],A[k]=A[k],A[j]
        d=A[j][j];A[j]=[x/d for x in A[j]]
        for i in range(n):
            if i!=j:
                d=A[i][j];A[i]=[x-d*y for x,y in zip(A[i],A[j])]
    return [a[n:]for a in A]

def mul(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    return out

def prod(*vv):
    p=[1]
    for v in vv:p=mul(p,v)
    return p

def hull(*aa):
    one=aa[0]*0+1
    return prod(*([-x,one]for x in aa))
def evaluate(p,x):
    s=0
    for a in p[::-1]:s=x*s+a
    return s
def D(p):return [i*p[i]for i in range(1,len(p))]
def I(p):
    one=p[-1]*0+1
    return sum(one*p[i]/(i+1)for i in range(0,len(p),2))
def J(p):
    one=p[-1]*0+1
    q=[-one*z/(2*i+2)for i,z in enumerate(p)]
    return [-sum(q),*q]

def num(H,q):return [I(mul(H[i+1:],q))for i in range(len(H)-1)]

def rem(p,L):
    n=len(L)-1
    p=list(p)+[0]*max(0,n-len(p))
    for i in range(len(p)-1,n-1,-1):
        t=p[i]
        for j in range(n):p[i-n+j]-=t*L[j]
    return p[:n]

def exact_chart(a):
    r,s,t,v=a
    zero=r*0;one=zero+1
    B=[-one,zero,one]
    F=prod(B,hull(r,s,t,v))
    m=[I([0]*j+F)for j in range(8)]
    P=[w[0]for w in solve([m[i:i+4]for i in range(4)], [[-x]for x in m[4:]])]+[one]
    H=mul(F,P)
    kap=num(H,[1])
    P6=prod(P,hull(r,v))
    L=prod(B,hull(r,s,t))
    pu=I(prod(P6,J(L)))
    assert live(pu), "first six-tail pivot"
    u=I(prod(P6,J([0]+L)))/pu
    P7=mul(P6,[-t,one])
    W=prod([-u,one],kap)
    Q=prod(B,hull(u,r,s))
    qa=prod(B,hull(u,s));qb=prod(B,hull(u,r))
    inputs=[Q,[0]+Q,qb,qa]
    Ns=[num(P7,J(p))for p in inputs]
    cols=[rem([0]*j+W,P7)for j in range(7)]
    # One common inverse: n_q/W and the degree 0,1,2 interpolation monomials/W.
    rhs=Ns+[[0]*i+[1]+[0]*(6-i)for i in range(3)]
    evs=list(map(list,zip(*solve(list(zip(*cols)),list(zip(*rhs))))))
    dp=evaluate(D(P7),r)
    assert live(dp), "later repeat cardinal derivative"
    ff=[[rem([0]*i+g,P7)[-1]for i in range(3)]for g in evs[:4]]
    mu=[evaluate(n,r)/dp for n in Ns]
    C=[g+[m]for g,m in zip(ff,mu)]
    A=[mu[0]*ff[1][i]-mu[1]*ff[0][i]for i in range(2)]
    assert live(A[0]) and live(mu[0]), "normal-direction and split pivots"
    R0=-A[1]/A[0]
    g0=-(R0*ff[0][0]+ff[0][1])/mu[0]
    residuals=[(f[1]-r*f[0])*R0+f[2]-r*f[1]for f in ff[:2]]
    Ws=evaluate(W,s);assert live(Ws)
    cs=evaluate(P7,s)/(s-r)/dp
    S=[s**i/Ws-evaluate(g,s)for i,g in enumerate(evs[4:])]+[-cs]
    return residuals,(P,H,kap,P7,W,u,R0,g0,C,S,A[0],mu[0],pu)
