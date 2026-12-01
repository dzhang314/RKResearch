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


def ingress(pts):
    b,c,d=pts
    z=b*0;one=z+1
    B=[-one,z,one]
    Q=prod(B,hull(b,c,d))
    m=[I([0]*i+Q)for i in range(8)]
    R=[v[0]for v in solve([m[i:i+4]for i in range(4)], [[-v]for v in m[4:]])]+[one]
    H=mul(Q,R)
    P6=prod([one,one],[-b,one],R)
    vals=[I([0]*4+H),I(mul(P6,J(Q))),I(mul(P6,J([0]+Q)))]
    return vals,(R,H,P6,Q)
