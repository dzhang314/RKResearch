"""Exact bivariate cofactors via a scaled degree-five multiplication matrix."""
from flint import fmpz_poly as Z
from functools import reduce

one=Z([1])
zero=Z()

def columns(P):
    data=P.to_dict()
    x,y=map(int,P.degrees())
    return [Z([int(data.get((i,j),0)) for j in range(y+1)]) for i in range(x+1)]

def univariate_in_u(P):
    r=columns(P)
    assert len(r)==1
    return r[0]

def exact_quot(a,b):
    c,d=divmod(a,b)
    assert not d and c*b==a
    return c

def bareiss(M):
    A=[r.copy() for r in M]
    old=one
    sign=1
    for k in range(len(A)-1):
        ind=next((j for j in range(k,len(A)) if A[j][k]),None)
        if ind is None:
            return zero
        if ind!=k:
            sign=-sign
            A[k],A[ind]=A[ind],A[k]
        p=A[k][k]
        for i in range(k+1,len(A)):
            for j in range(k+1,len(A)):
                A[i][j]=exact_quot(p*A[i][j]-A[i][k]*A[k][j],old)
            A[i][k]=zero
        old=p
    return sign*A[-1][-1]

def cofactors(E,F,result):
    e,f=columns(E),columns(F)
    m,n=len(e)-1,len(f)-1
    a=e[-1]
    powers=[one]
    for _ in range(m*n):
        powers.append(powers[-1]*a)
    kmax=n+m-1
    trace=[[one if i==j else zero for i in range(m)] for j in range(m)]
    # rem[g^k] has denominator a^max(0,k-m+1).
    for k in range(m,kmax+1):
        s=trace[-1]
        trace.append([a*s[i-1]-s[-1]*e[i] if i else -s[-1]*e[i] for i in range(m)])
    nscale=[max(0,n+j-m+1) for j in range(m)]
    cols=[]
    for j,k in enumerate(nscale):
        coeffs=[sum((v*powers[k-max(0,i+j-m+1)]*trace[i+j][t] for i,v in enumerate(f)if v),zero)
                for t in range(m)]
        common=reduce(lambda v,p:v.gcd(p),coeffs,powers[k])
        # Keep the complete common (not necessarily a full a power), in
        # order for exact cofactor reconstruction to work automatically.
        den=exact_quot(powers[k],common)
        cols.append((list(exact_quot(x,common) if x else zero for x in coeffs),den))
    B=[]
    for j,(q,s) in enumerate(cols):
        M=[[col[i] for k,(col,_) in enumerate(cols)if j!=k]for i in range(1,m)]
        co=(-1)**j*bareiss(M)
        scale=reduce(lambda x,y:x*y,[d for k,(_,d) in enumerate(cols)if j!=k],one)
        b=exact_quot(powers[n]*co,scale) if co else zero
        B.append(b)
    # E*A = R-F*B: divide by the original E, without losing any factors.
    C=[zero]*(n+m)
    C[0]=result
    for i,x in enumerate(f):
        for j,y in enumerate(B):
            C[i+j]-=x*y
    A=[zero]*n
    for j in range(n-1,-1,-1):
        A[j]=exact_quot(C[j+m],a) if C[j+m] else zero
        for i,x in enumerate(e):
            C[j+i]-=A[j]*x
    assert not any(C)
    return A,B

def mpoly(ctx, q):
    return ctx.from_dict({(i,j):int(c) for i, p in enumerate(q)for j,c in enumerate(p)if c})
