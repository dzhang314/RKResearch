"""Reproduce Ketcheson pipeline over small prime fields and local residue rings; independent tree enumeration."""
import math
import sys
import numpy as np
from sympy import nextprime
sys.path.insert(0,sys.argv[1])
import build as F

def trees(p):
    by=[[],[()]]
    for n in range(2,p+1):
        pool=[(t,k) for k in range(1,n) for t in by[k]]
        def forests(k,pos):
            if not k:
                yield ()
            else:
                for i in range(pos,len(pool)):
                    t,w=pool[i]
                    if w>k: break
                    for tail in forests(k-w,i):
                        yield (t,)+tail
        by.append(list(forests(n-1,0)))
    return by

def verify(A,b,p,ell,by):
    # Exact integer arithmetic (the moduli and stage sizes here fit into int64).
    A=np.asarray(A,dtype=np.int64)
    b=np.asarray(b,dtype=np.int64)
    assert np.all(np.triu(A)==0)
    integrated={}
    count=0
    for k in range(1,p+1):
        for t in by[k]:
            v=np.ones(len(b),dtype=np.int64)
            fac=k
            for u in t:
                v=v*integrated[u][0]%ell
                fac=fac*integrated[u][1]%ell
            assert (int(b@v)*fac)%ell==1, (k,t)
            integrated[t]=(A@v%ell,fac)
            count+=1
    return count

def local_vinv(a):
    return np.array([pow(int(x),-1,F.P) for x in a],dtype=np.int64)

def local_elim(A):
    """Unit-pivot elimination for a split-surjective transpose over a local ring."""
    m,k=A.shape
    M=A.copy()
    E=np.eye(m,dtype=np.int64)
    piv=[]
    for c in range(k):
        r=next((i for i in range(m)
                if i not in piv and math.gcd(int(M[i,c]),F.P)==1),None)
        assert r is not None, "no unit pivot"
        t=pow(int(M[r,c]),-1,F.P)
        M[r]=F.red(M[r]*t)
        E[r]=F.red(E[r]*t)
        for i in range(m):
            if i!=r and M[i,c]!=0:
                t=M[i,c]
                M[i]=F.red(M[i]-t*M[r])
                E[i]=F.red(E[i]-t*E[r])
        piv.append(r)
    assert np.array_equal(M[piv],np.eye(k,dtype=np.int64))
    free=[i for i in range(m) if i not in piv]
    assert not np.any(M[free])
    L=E[piv]
    ker=[E[i] for i in free]
    assert np.array_equal(F.matmul(L,A),np.eye(k,dtype=np.int64))
    assert all(not np.any(F.vecmat(v,A)) for v in ker)
    return L,ker

def main(prime_power):
    if prime_power:
        F.vinv=local_vinv
        F.inverse_pick=lambda A:local_elim(A)[0]
        F.left_kernel=lambda A:local_elim(A)[1]
        print("order prime modulus stages successes trees_per_tableau attempts")
    else:
        print("order prime stages successes trees_per_tableau attempts")
    for p in range(3,14):
        n=(p-1)//2
        N=3*p+math.isqrt(4*p**3)//3
        ell=int(nextprime(2*N+n+1))
        F.P=ell**2 if prime_power else ell
        if prime_power:
            # Choose representative parameters in the prime residue field,
            # but solve the entire construction afresh modulo ell squared.
            F.rnd=lambda rng: rng.randrange(1,ell)
        by=trees(p)
        counts=[len(ts) for ts in by[1:]]
        assert counts==[1,1,2,4,9,20,48,115,286,719,1842,4766,12486][:p]
        checked=[]
        attempts=0
        limit=1000 if prime_power else 20
        for seed in range(4):
            for retry in range(limit):
                attempts+=1
                try:
                    A,c,b,_,_=F.method(p,seed=1000*seed+p+100000*retry,mode="trigen")
                    break
                except (AssertionError,ValueError,RuntimeError):
                    if retry==limit-1:
                        raise
            assert np.array_equal(np.asarray(A).sum(axis=1)%F.P,c)
            assert len(b)==F.acount(p,"trigen")
            assert len(b)<=N
            checked.append(verify(A,b,p,F.P,by))
        prefix=f"{p} {ell} {F.P}" if prime_power else f"{p} {ell}"
        print(f"{prefix} {len(b)} {len(checked)} {checked[0]} {attempts}",flush=True)

if __name__=="__main__":
    main("--prime-power" in sys.argv[2:])
