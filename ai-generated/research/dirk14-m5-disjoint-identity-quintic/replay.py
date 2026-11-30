#!/usr/bin/env python3
from itertools import permutations
from math import isqrt,lcm
try:
    from flint import fmpz_poly
except ImportError:
    fmpz_poly = None

D=[1,-27,225,-825,1485,-1287,429]
G=[0]+D
U=lcm(*range(1,8))
expected={1361:(295,141,1237),202751:(155223,119350,106759),202987:(56164,103991,39960)}

def eval_ff(f,x,p):
    r=0
    for z in f[::-1]:
        r=(r*x+z)%p
    return r

def q_ff(f,x,p):
    q=f[1:]
    for i in range(len(q)-2,-1,-1):
        q[i]=(q[i]+x*q[i+1])%p
    assert (f[0]+x*q[0])%p == 0
    return q

def q_z(f,x,p):
    # Exact integer synthetic quotient; the integer remainder is a multiple of p.
    q=[0]*(len(f)-1)
    q[-1]=f[-1]
    for j in range(len(q)-2,-1,-1):
        q[j]=f[j+1]+x*q[j+1]
    rem=f[0]+x*q[0]
    assert rem%p == 0
    if fmpz_poly is not None:
        qq,rr=divmod(fmpz_poly(f),fmpz_poly([-x,1]))
        assert qq==fmpz_poly(q) and rr==fmpz_poly([rem])
    return q

def test(f,omitted,at,k,p):
    a,b=f[:],f[:]
    for o in omitted:
        a=q_ff(a,o,p)
        b=q_z(b,o,p)
    assert a==[c%p for c in b]
    mod=sum(c*pow(at,i+k+1,p)*pow(i+k+1,-1,p) for i,c in enumerate(a))%p
    zJ=[0]*(k+1)+[c*(U//(i+k+1)) for i,c in enumerate(b)]
    zval=sum(c*at**i for i,c in enumerate(zJ))
    assert mod!=0 and zval!=0 and zval%p==(U*mod)%p
    if fmpz_poly is not None:
        assert int(fmpz_poly(zJ)(at))==zval
    return mod

def run(p):
    assert all(p%j for j in range(2,isqrt(p)+1))
    assert p>7 and U%p!=0 and D[-1]%p!=0
    roots=[r for r in range(p) if eval_ff(D,r,p)==0]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    check=D[:]
    for r in roots:
        check=q_ff(check,r,p)
    assert check==[D[-1]%p]
    prod=[1,1,1]
    for a,b in permutations(roots,2):
        prod[0]=prod[0]*test(G,[a,b],a,0,p)%p
        prod[1]=prod[1]*test(D,[a],b,1,p)%p
    for a in roots:
        prod[2]=prod[2]*test(D,[a],a,1,p)%p
    assert tuple(prod)==expected[p]
    print(f"{p}: {roots}; 30 / 30 / 6 primitive products {prod}")

if __name__=="__main__":
    print("Exact stdout: finite modular + integer Horner and division" +
          (" + FLINT" if fmpz_poly is not None else " (optional FLINT not present)"))
    for prime in expected:
        run(prime)
