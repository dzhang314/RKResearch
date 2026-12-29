"""Modular checks of the algebraic Birkhoff leading-block certificate."""
from math import prod, isqrt

def prime(n):
    return n>=2 and all(n%k for k in range(2,isqrt(n)+1))

def fall(m,j):
    return prod(range(m-j+1,m+1)) if m>=j else 0

def rank(A,p):
    A=[list(map(lambda x:x%p,row)) for row in A]
    r=0
    for j in range(len(A[0])):
        k=next((k for k in range(r,len(A)) if A[k][j]),None)
        if k is None: continue
        A[k],A[r]=A[r],A[k]
        inv=pow(A[r][j],-1,p)
        A[r]=[x*inv%p for x in A[r]]
        for k in range(r+1,len(A)):
            if A[k][j]:
                f=A[k][j]
                A[k]=[(x-f*y)%p for x,y in zip(A[k],A[r])]
        r+=1
        if r==len(A): break
    return r

def check(d,p):
    L=d*(d+1)//2
    cols=[(i,j) for i in range(d) for j in range(i,d)]
    # Split m into consecutive blocks of sizes d,d-1,...,1.
    block=[i for i in range(d) for _ in range(d-i)]
    offsets=[0]
    end=0
    for i in range(d-1):
        end+=d-i
        offsets.append(offsets[-1]+2*end-1)
    slope=[2*(d-1-i) for i in range(d)]
    def g(i,m): return slope[i]*m+offsets[i]
    exps=[[g(i,m)-g(block[m],m) for i,j in cols] for m in range(L)]
    assert all(e>=0 for row in exps for e in row)
    assert all((exps[m][k]==0)==(i==block[m])
               for m in range(L) for k,(i,j) in enumerate(cols))
    constant=[[fall(m,j) if exps[m][k]==0 else 0
               for k,(i,j) in enumerate(cols)] for m in range(L)]
    assert rank(constant,p)==L
    for t in range(2,p):
        sites=[pow(t,s,p) for s in slope]
        if len(set(sites))<d: continue
        scaled=[[fall(m,j)*pow(t,exps[m][k],p)%p
                 for k,(i,j) in enumerate(cols)] for m in range(L)]
        if rank(scaled,p)!=L: continue
        V=[[fall(m,j)*pow(sites[i],m-j,p)%p if m>=j else 0
            for i,j in cols] for m in range(L)]
        # Diagonal scaling relation, checked exactly.
        for m in range(L):
            for k,(i,j) in enumerate(cols):
                fac=pow(t,(slope[i]*j+offsets[i]-g(block[m],m))%(p-1),p)
                assert V[m][k]*fac%p==scaled[m][k]
        assert rank(V,p)==L
        return True
    # The univariate substitution can have unnecessarily many roots.
    # The generic multivariable grid bound is stronger, so failure here
    # would not refute it.
    return False

if __name__=='__main__':
    total=found=0
    for d in range(2,13):
        L=d*(d+1)//2
        ps=[p for p in range(max(L+1,d*(L-d+1)+1),3000) if prime(p)][:20]
        for p in ps:
            total+=1; found+=check(d,p)
    print(f"{total} leading-block certificates, {found} explicit nonsingular modular site tuples")
