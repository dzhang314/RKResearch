"""Exact nested integer resultants for the finite-characteristic gate."""
from math import comb, gcd, isqrt, lcm

from sympy import resultant, symbols

x, y = symbols("x y")
PRIMES = {6: 43, 7: 1237, 8: 1033, 9: 3529, 10: 523}
SMALL = [p for p in range(2, 2000) if all(p % d for d in range(2,isqrt(p)+1))]


def remove(value, primes):
    value = abs(int(value))
    assert value
    factors = []
    for p in primes:
        e = 0
        while value % p == 0:
            value //= p
            e += 1
        if e:
            factors.append((p,e))
    return value,factors


for q, witness in PRIMES.items():
    n = q-1
    scale = lcm(*range(1,2*q+1))
    d = [k*(-1)**(q-k)*comb(q,k)*comb(q+k,k) for k in range(1,q+1)]
    dx = sum(a*x**i for i,a in enumerate(d))
    dy = dx.subs(x,y)
    omitted = [sum(d[j]*y**(j-1-i) for j in range(i+1,q)) for i in range(n)]
    V = sum(a*x**(i+2)*(scale//(i+2)) for i,a in enumerate(omitted))
    W = sum(a*b*(scale//(i+j+2)-scale//(i+j+3))
            for i,a in enumerate(omitted) for j,b in enumerate(omitted))
    matrix = int(resultant(dy,resultant(dx,V,x),y))
    terminal = int(resultant(dy,V.subs(x,1),y))
    mass = int(resultant(dy,W,y))
    assert all(z and z % witness for z in (matrix,terminal,mass))
    tiny = [p for p in SMALL if p <= 2*q]
    matrix_paid,_ = remove(matrix,tiny)
    terminal_paid,_ = remove(terminal,tiny)
    mass_paid,mass_factors = remove(mass,tiny)
    assert mass_paid == 1
    leftovers = terminal_paid
    common = gcd(leftovers,matrix_paid)
    while common > 1:
        leftovers //= common
        common = gcd(leftovers,matrix_paid)
    assert leftovers == 1
    matrix_left,small_bad = remove(matrix_paid,[p for p in SMALL if p > 2*q])
    print("q",q,"resultant bit lengths",
          *(abs(z).bit_length() for z in (matrix,terminal,mass)))
    print("stripped matrix",matrix_paid)
    print("bad prime factors below 2000",small_bad,"remaining cofactor",matrix_left)
    print("mass factorization",mass_factors,"terminal new residue",leftovers)
