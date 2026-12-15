#!/usr/bin/env python3
"""Exact factor tests for the proper exceptional block in the saturated fifth chart."""
from itertools import combinations, permutations
from math import comb, isqrt, prod

D = [1,-27,225,-825,1485,-1287,429]
def leg(n,j):
    return (-1)**(n+j)*comb(n,j)*comb(n+j,j) if j<=n else 0
assert [56*d for d in D] == [(j+1)*leg(7,j+1) for j in range(7)]
H8 = [leg(6,j)+leg(7,j) for j in range(8)]

def run(p, expected):
    assert p>8 and 429 % p and all(p % i for i in range(2,isqrt(p)+1))
    inv = lambda x: pow(x,-1,p)
    def ev(f,x):
        return sum(v*pow(x,i,p) for i,v in enumerate(f)) % p
    def J(f,x,s=0):
        return sum(v*pow(x,i+s+1,p)*inv(i+s+1) for i,v in enumerate(f)) % p
    def hull(xs):
        f=[1]
        for x in xs:
            f=[(u-x*v)%p for u,v in zip([0]+f,f+[0])]
        return f
    def fit(xs,vs):
        out=[0]*len(xs)
        for x,v in zip(xs,vs):
            b=hull(y for y in xs if y!=x)
            z=v*inv(ev(b,x))
            out=[(u+z*t)%p for u,t in zip(out,b)]
        assert all(ev(out,x)==v%p for x,v in zip(xs,vs))
        return out
    def det(M):
        n=len(M)
        return sum((-1)**sum(a>b for i,a in enumerate(sig) for b in sig[i+1:])
                   *prod(row[j] for row,j in zip(M,sig))
                   for sig in permutations(range(n)))%p
    def comp(f):
        return [[(int(i==j+1) if j<3 else -f[i]*inv(f[4]))%p
                 for j in range(4)] for i in range(4)]
    def df(f,x):
        return ev([(i+1)*v for i,v in enumerate(f[1:])],x)
    def line_norm(M,a,b):
        return det([[int(i==j)*a + b*M[i][j] for j in range(4)] for i in range(4)])
    def quad_norm(M,a,b,c):
        pairs=list(combinations(range(4),2))
        data=[]
        for i,j in pairs:
            row=[]
            for k,l in pairs:
                u=int(i==k and j==l)
                deriv=M[i][k]*int(j==l)-M[j][k]*int(i==l) + int(i==k)*M[j][l]-int(j==k)*M[i][l]
                square=M[i][k]*M[j][l]-M[j][k]*M[i][l]
                row.append(a*u+b*deriv+c*square)
            data.append(row)
        return det(data)
    roots=[x for x in range(2,p) if ev(D,x)==0]
    assert len(roots)==6 and all(v*429%p==d%p for v,d in zip(hull(roots),D))
    grid=[0,1]+roots
    beta={x:J(hull(y for y in grid if y!=x),1)*inv(ev(hull(y for y in grid if y!=x),x))%p for x in grid}
    assert all(beta.values()) and all(ev(H8,x) for x in roots)
    rec=[1]*5
    for a in roots:
        f_roots=[x for x in roots if x!=a]
        F=hull(f_roots)
        assert ev(F,0) and ev(F,a)
        T={x:J(F,x,1) for x in roots}
        S={x:(J(F,1)-J(F,1,1)-J(F,x)+J(F,x,1))%p for x in f_roots}
        assert all(T.values()) and all(S.values())
        f=fit(f_roots,[-beta[x]*df(F,x)*T[x]*S[x] for x in f_roots])
        assert f[-1] and all(ev(f,x) for x in f_roots)
        M=comp(f)
        # j=4,5,6: R(a) divided by the common nonzero a F(a).
        u,v,w=[sum(T[x]*pow(x,i,p)*inv(x*df(F,x)*(a-x)*ev(f,x)) for x in f_roots)%p
               for i in range(3)]
        vals=[u,line_norm(M,v,-u),quad_norm(M,w,-v,u)]
        assert all(vals), (p,a,vals)
        for i,val in enumerate(vals):
            rec[i]=rec[i]*val%p
        for rho in f_roots:
            q_roots=[x for x in f_roots if x!=rho]
            Q=hull(q_roots)
            u,v=[sum(pow(x,i,p)*ev(H8,x)*inv(T[x]*df(Q,x)) for x in q_roots)%p for i in range(2)]
            vals=[line_norm(M,v,-u),u]
            assert all(vals), (p,a,rho,vals)
            for i,val in enumerate(vals,3):
                rec[i]=rec[i]*val%p
    assert rec == list(expected) and all(rec)
    print(f"{p}: 6 fixed quintics, 30 ordered placements; products {rec}")

for prime, expected in [
    (1237,[274,288,751,461,540]),
    (1361,[372,1258,155,1178,1334]),
    (202751,[1692,181623,13663,125532,59420]),
    (202987,[193449,58757,32264,56253,169646]),
]:
    run(prime,expected)
