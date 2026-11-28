"""Exact paired primitive linear-form divisor enumeration."""
from fractions import Fraction as Q
from itertools import combinations
from functools import lru_cache
from math import factorial,gcd,lcm,prod
from sympy import factorint

def off(n):
    n=abs(n)
    while n and (a:=gcd(n,factorial(12)))>1:n//=a
    return n

@lru_cache(None)
def factor(n):
    r={int(p):int(e) for p,e in factorint(n).items()}
    assert prod(p**e for p,e in r.items())==n
    return r
@lru_cache(None)
def divs(n):
    Z=[1]
    for p,e in factor(n).items():
        Z=[a*p**i for a in Z for i in range(e+1)]
    return tuple(sorted(Z))
@lru_cache(65536)
def offI(x):return off(x)

def forms_for(A):
    b=[]
    for a,c,H in A:
        if not H:continue
        t=[abs(a*v-c*u) for u,v,_ in A if a*v-c*u]
        b.append((a,c,H*lcm(*(x//offI(x) for x in t))))
    return sorted(b,key=lambda q:len(divs(q[-1])))[:7]

def extend(A,product_outside=0):
    F=forms_for(A)
    assert len(F)==7
    ans=set(); done=set()
    for (a,b,M),(c,d,N) in combinations(F,2):
        det=a*d-b*c
        for p in divs(M):
            p0=offI(p)
            for q in divs(N):
                if product_outside and product_outside%(p0*offI(q)):continue
                # Reduced denominator normalization fixes one overall sign.
                for v in (q,-q):
                    n,e=d*p-b*v,a*v-c*p
                    if n%det or e%det:continue
                    n//=det;e//=det
                    if e<0:n,e=-n,-e
                    if e<=0 or gcd(n,e)!=1 or (n,e) in done:continue
                    done.add((n,e))
                    pu=1
                    for a0,b0,D in A:
                        h=a0*n+b0*e; su=offI(abs(h))
                        if not su or (D and D%su):break
                        if product_outside:
                            pu*=su
                            if product_outside%pu:break
                    else:ans.add(Q(n,e))
    return sorted(ans)
