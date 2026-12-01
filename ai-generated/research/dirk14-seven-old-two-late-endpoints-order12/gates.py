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


def geometry(tt):
    a,r,s,t,Z,Y=tt
    one=a*0+1;zero=a*0
    B=[-one,zero,one]
    H0=prod(B,hull(*tt))
    m=[I([0]*j+H0)for j in range(6)]
    P=[v[0]for v in solve([m[i:i+3]for i in range(3)], [[-w]for w in m[3:]])]+[one]
    H=mul(H0,P)
    kap=num(H,[one])
    T6=prod(P,hull(t,Z,Y)); S7=mul(T6,[one,one])
    S6=prod(P,hull(Z,Y),[one,one])
    Q0=prod(B,hull(a,r,s))
    qs=[Q0,[0]+Q0,prod(B,hull(a,r)),prod(B,hull(a,s))]
    ns=[num(S7,J(q))for q in qs]
    cols=[rem([0]*j+kap,T6)for j in range(6)]
    rhs=ns+[[0]*i+[one]+[0]*(5-i)for i in range(3)]
    # R*n_q/kappa modulo six proper receivers, then extend at -1 with zero.
    ts=list(map(list,zip(*solve(list(zip(*cols)),list(zip(*[rem(q,T6)for q in rhs]))))))
    den=evaluate(T6,-one);assert live(den)
    F=[[-evaluate(rem([0]*i+v,T6),-one)/den for i in range(3)]for v in ts[:4]]
    y,z=(1+Y)/2,(1+Z)/2
    hy=-y**3/(36*(1-y))
    hz=z**3*(2*y-z)/(36*(1-y)*(y-2*z))
    rr=[p[0]for p in solve([[one,Y,Y*Y],[one,Z,Z*Z],F[0]],
                           [[hy*evaluate(kap,Y)],[hz*evaluate(kap,Z)],[zero]])]
    gg=[evaluate(v,s)-evaluate(v,-one)/den*evaluate(T6,s)for v in ts[4:]]
    leverage=evaluate(rr,s)/evaluate(kap,s)-sum(x*y for x,y in zip(gg,rr))
    return [I(mul(S6,J(mul(Q0,[-t,one])))),sum(x*y for x,y in zip(F[1],rr))],(
        P,H,kap,S6,S7,qs,ns,F,rr,leverage,hy,hz)
