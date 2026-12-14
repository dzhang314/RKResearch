"""Literal nonnegative prescribed-diagonal order-five SDIRK over Q(sqrt2,sqrt3)."""
from fractions import Fraction as F
from math import prod, isqrt
from check_positive_diagonal_prefix import tree_types
def Q(c,s2=0,s3=0,s6=0):return tuple(map(F,(c,s2,s3,s6)))
zero=Q(0);one=Q(1)
def plus(x,y):return tuple(a+b for a,b in zip(x,y))
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def scale(x,y):return tuple(a*y for a in x)
def mul(x,y):
    out=[F(0)]*4
    for i,s in enumerate(x):
        if s:
            for j,t in enumerate(y):
                if t:
                    out[i^j]+=s*t*((2 if i&j&1 else 1)*(3 if i&j&2 else 1))
    return tuple(out)
def summ(xx):
    z=zero
    for y in xx:z=plus(z,y)
    return z
def product(xx):
    z=one
    for y in xx:z=mul(z,y)
    return z
def nonnegative(x):
    if x==zero:return True
    D=10**20
    low=[F(isqrt(N*D**2),D) for N in [1,2,3,6]]
    high=[low[0]]+[l+F(1,D) for l in low[1:]]
    return sum(v*(l if v>=0 else h) for v,l,h in zip(x,low,high))>0
def main():
    p=5
    gamma=F(1,9*24**4)
    gg=[Q(F(1,2),s3=F(-1,6)),Q(F(1,2),s3=F(1,6))]
    rr=[Q(F(2,5),s6=F(-1,10)),Q(F(2,5),s6=F(1,10))]
    gw=[Q(F(1,2))]*2
    rw=[Q(F(4,9),s6=F(-1,36)),Q(F(4,9),s6=F(1,36))]
    A=[{}];B=[zero]; C=[Q(gamma)]
    def stage(x,d):
        if not d:return 0
        taps={}
        for node,wt in zip(gg+rr,[mul(sub(x,Q(9*gamma)),y) for y in gw]+[scale(w,9*gamma) for w in rw]):
            j=stage(mul(node,x),d-1)
            taps[j]=plus(taps.get(j,zero),wt)
        assert all(nonnegative(w) for w in taps.values())
        assert plus(Q(gamma),summ(taps.values()))==x
        A.append(taps);B.append(zero);C.append(x)
        return len(A)-1
    for node,w in zip(rr+[one],rw+[Q(F(1,9))]):
        assert nonnegative(w)
        B[stage(node,p-1)]=w
    assert len(A)==3*(1+4+16+64)+1
    assert all(j<i for i,r in enumerate(A) for j in r)
    def extension(f):
        return [plus(scale(f[i],gamma),summ(mul(v,f[j]) for j,v in row.items()))
                for i,row in enumerate(A)]
    T,order=tree_types(p,False); U=[]; sizes=[]
    for t,v in enumerate(T):
        f=[product(U[j][i] for j in v) for i in range(len(A))]
        n=order[t]*prod(sizes[j] for j in v);sizes.append(n)
        assert summ(mul(w,z) for w,z in zip(B,f) if w)==Q(F(1,n))
        U.append(extension(f))
    assert tuple(U[0])==tuple(C)
    mu=summ(mul(b,product([c]*p)) for b,c in zip(B,C) if b)
    diff=sub(mu,Q(F(1,p+1)))
    assert diff!=zero
    print(f"Literal all-nonnegative {len(A)}-stage width, gamma {gamma}, all {len(T)} raw weights through p={p}, first unpaid bush residual {diff}.")
if __name__=='__main__':main()
