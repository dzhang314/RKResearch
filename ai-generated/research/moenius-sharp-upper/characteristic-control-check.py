"""Exact prime and prime-power control for the two-stage order-three SDIRK condition."""
from math import isqrt

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

def f(x):
    return 6*x*x-6*x+1

def conditions(g, m):
    b = pow(2,-1,m)
    c = (g,1-g)
    A = ((g,0),(1-2*g,g))
    ac = tuple(sum(a*x for a,x in zip(row,c)) for row in A)
    return ((2*b-1)%m, (2*b*sum(c)-1)%m,
            (3*b*sum(x*x for x in c)-1)%m,
            (6*b*sum(ac)-1)%m)

def run():
    primes = lifts = roots = 0
    for p in range(5,500):
        if not prime(p): continue
        primes += 1
        sol = [g for g in range(p) if f(g)%p==0]
        assert len(sol)==(2 if p%12 in (1,11) else 0)
        for g in sol:
            roots += 1
            assert conditions(g,p)==(0,0,0,0)
            m=p
            for _ in range(2):
                # Unique Hensel lift, tested by enumeration of the p possible lifts.
                candidates=[g+k*m for k in range(p) if f(g+k*m)%(p*m)==0]
                assert len(candidates)==1
                g=candidates[0]; m*=p; lifts+=1
                assert conditions(g,m)==(0,0,0,0)
    print(f"{primes} primes, {roots} roots, {lifts} unique prime-power lifts")
if __name__=='__main__': run()
