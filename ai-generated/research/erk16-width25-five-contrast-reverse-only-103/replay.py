#!/usr/bin/env python3
"""Direct all-geometric characteristic-103 reverse-only packet, two pivots."""
from itertools import combinations
from functools import reduce
from flint import fmpq, fmpq_poly, nmod_mpoly_ctx

def verify_normalization():
    F=fmpq
    X=fmpq_poly([0,1])
    H=[X**2-F(6,5)*X+F(3,10),
       X**3-F(6,5)*X+F(2,5),
       X**4-F(8,7)*X+F(3,7)]
    T=[X/5-F(3,20), X**2/6+F(2,15)*X-F(1,5),
       X**3/7+F(5,42)*X**2+F(2,21)*X-F(3,14)]
    for h,l in zip(H,T):
        assert not (X*h).integral()(1) and not (X**2*h).integral()(1)
        assert (X*(X-1)*h).integral()==X**2*(X-1)**2*l
    assert T[0].resultant(T[1])==F(-1,4000)
    return H,T

def run():
    h,t0=verify_normalization()
    p=103
    C=nmod_mpoly_ctx.get(('a','r','t'),p)
    a,r,t=C.gens()
    zero=C.constant(0)
    inv=lambda n:pow(n,-1,p)
    cast=lambda x:int(x.numer()%p)*inv(int(x.denom()%p))%p
    H=[[cast(g[k]) for k in range(5)] for g in h]
    T=[sum((cast(g[k])*r**k for k in range(g.degree()+1)),zero) for g in t0]
    def det(A):
        if len(A)==1:
            return A[0][0]
        return sum(((-1)**j*c*det([v[:j]+v[j+1:] for v in A[1:]])
                    for j,c in enumerate(A[0]) if c),zero)
    for pivot in (0,1):
        f=[j for j in range(3) if j!=pivot]
        qhat=[zero]*3
        qhat[f[0]]=T[pivot]
        qhat[f[1]]=t*T[pivot]
        qhat[pivot]=-T[f[0]]-t*T[f[1]]
        q=[a**(4-k)*sum((qhat[j]*H[j][k] for j in range(3)),zero)
           for k in range(5)]
        b=a*r
        beta=lambda k:inv((k+2)*(k+3))
        moments=[sum((c*(beta(i+k+2)-(a+b)*beta(i+k+1)+a*b*beta(i+k))
                      for k,c in enumerate(q)),zero) for i in range(8)]
        matrix=[[moments[i+j] for j in range(3)] for i in range(6)]
        minors=[det([matrix[i] for i in rr]) for rr in combinations(range(6),3)]
        assert len(minors)==20
        C=[sum(((j+1)**n*m for j,m in enumerate(minors)),zero)
           for n in (2,3,5,7,11)]
        assert all(c.degrees()==(18,12,3) for c in C)
        G=[C[0].resultant(c,'t') for c in C[1:]]
        common=reduce(lambda a,b:a.gcd(b),G)
        pattern=a**9*T[pivot]**9
        assert common%pattern==0 and (common//pattern).is_constant()
        G=[g//common for g in G]
        assert all(g.degrees()==(90,45,0) for g in G)
        rs=[G[0].resultant(g,'r') for g in G[1:3]]
        assert all(q.degrees()==(6723,0,0) for q in rs)
        assert rs[0].gcd(rs[1])==a**1377
        print('T'+str(pivot+2),'binary count',len(G),
              'pivot factor a^9 T^9','bidegree',(90,45),
              'resultant degrees',(6723,6723),'gcd a^1377',flush=True)

if __name__=='__main__':
    run()
