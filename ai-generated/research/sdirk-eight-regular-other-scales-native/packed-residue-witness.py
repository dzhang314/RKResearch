"""Untrusted exact integer witnesses for a certified packed product."""
from flint import fmpz_poly, nmod_poly

def make_product_witness(modulus, opening, prime, left, right, result):
    H = fmpz_poly(modulus)
    M = list(map(fmpz_poly, opening))
    a, b, c = [list(map(fmpz_poly, v)) for v in (left,right,result)]
    Z0 = fmpz_poly()
    f = lambda x: nmod_poly([int(y)%prime for y in x],prime)
    e = len(M)-1
    P = [Z0]*max(len(a)+len(b)-1,len(c),0)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            P[i+j] += x*y
    for i, x in enumerate(c):
        P[i] -= x
    hf = f(H)
    mf = list(map(f,M))
    S = [nmod_poly([],prime)] * max(0,len(P)-e)
    T = [f(x)%hf for x in P]
    for i in range(len(T)-1,e-1,-1):
        ss = T[i]
        S[i-e]=ss
        if ss:
            for j,t in enumerate(mf):
                T[i-e+j]=(T[i-e+j]-ss*t)%hf
    assert not any(T)
    def zpoly(x):
        return fmpz_poly(list(map(int,x)))
    S = list(map(zpoly,S))
    Q = []
    W = []
    for i, x in enumerate(P):
        for j, t in enumerate(M):
            if 0 <= i-j < len(S):
                x -= t*S[i-j]
        q,r=divmod(f(x),hf)
        assert not r
        q=zpoly(q)
        Q.append(q)
        w=x-H*q
        ints=[int(q) for q in w]
        assert all(k%prime==0 for k in ints)
        W.append(fmpz_poly([k//prime for k in ints]))
    def pack(xs):
        v=[list(map(int,x)) for x in xs]
        while v and not v[-1]:
            v.pop()
        return v
    judge = [pack(v) for v in (Q,S,W)]
    # Verify the original identity coefficient by coefficient, including
    # prime carries, without relying on the invariant used to find it.
    reconstruct = [Z0]*len(P)
    for i,q in enumerate(Q):
        reconstruct[i]+=H*q+prime*W[i]
    for i,s in enumerate(S):
        for j,t in enumerate(M):
            reconstruct[i+j]+=s*t
    assert P==reconstruct
    return judge

def bound(modulus,opening,p,l,r,out,w):
    n=lambda f: sum(abs(t) for col in f for t in col)
    d=lambda f: max((len(col)-1 for col in f),default=0)
    q,s,z=w
    cap=max(d(l)+d(r),d(out),len(modulus)-1+d(q),d(opening)+d(s),d(z))
    norm=n(l)*n(r)+n(out)+n([modulus])*n(q)+n(opening)*n(s)+p*n(z)
    return cap,norm
