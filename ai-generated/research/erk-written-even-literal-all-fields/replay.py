"""Exact all-characteristic zero pattern and pole checks, q=6..10."""
from itertools import combinations
from math import comb, gcd, isqrt, lcm, prod

from sympy import Matrix, Poly, gcd as pgcd, resultant, symbols

x, y, z = symbols("x y z")
DIAGONAL_FACTORS = {
    6: {283:2},
    7: {17:2,308491:2},
    8: {17:2,31:1,163:1,953:2,1327:2},
    9: {1471:2,10781:2,23789:2},
    10: {29:1,139:2,193:1,3767:2,1181444617:2},
}


def strip(value,q):
    value=abs(int(value))
    assert value
    for p in (2,3,5,7,11,13,17,19):
        if p<=2*q:
            while value % p==0: value//=p
    return value


for q, diag_factors in DIAGONAL_FACTORS.items():
    n=q-1
    s=lcm(*range(1,2*q+1))
    d=[k*(-1)**(q-k)*comb(q,k)*comb(q+k,k) for k in range(1,q+1)]
    D=sum(a*x**i for i,a in enumerate(d))
    dy=D.subs(x,y)
    omitted=[sum(d[j]*y**(j-1-i) for j in range(i+1,q)) for i in range(n)]
    v=[0,0]+[a*(s//(i+2)) for i,a in enumerate(omitted)]
    V=sum(a*x**i for i,a in enumerate(v))
    diag=V.subs(x,y)
    A=strip(resultant(dy,resultant(D,V,x),y),q)
    diagN=strip(resultant(dy,diag,y),q)
    assert all(p>2*q and all(p%d0 for d0 in range(2,isqrt(p)+1))
               for p in diag_factors)
    assert diagN==prod(p**i for p,i in diag_factors.items()) and A%diagN==0
    assert gcd(diagN,A//diagN)==1
    flags=[]
    for d0,v0,d1,v1 in ((D,x,dy,y),(dy,y,D,x)):
        polynomial=resultant(d0,V+z,v0)
        coeff=polynomial.diff(z).subs(z,0)
        exceptional=gcd(A,strip(resultant(d1,coeff,v1),q))
        flags.append(exceptional)
        if exceptional==67:
            assert (q,v0)==(8,x)
            parse=lambda e:Poly(e,v1,modulus=67)
            simultaneous=pgcd(pgcd(parse(d1),parse(polynomial.subs(z,0))),parse(coeff))
            assert simultaneous.degree()==0
    assert flags==([67,1] if q==8 else [1,1])
    print("q",q,"diag factors",diag_factors,"diagonal/off common",gcd(diagN,A//diagN),
          "source and target concentration candidates",flags)
    for p in diag_factors:
        gp=pgcd(Poly(dy,y,modulus=p),Poly(diag,y,modulus=p))
        assert gp.degree()>0

        def in_Y(value):
            return Poly(value,y,modulus=p).rem(gp)

        def modulo_O(coefficients):
            sequence=[in_Y(value) for value in coefficients]
            divisor=[in_Y(a*pow(d[-1],-1,p)) for a in omitted]
            assert divisor[-1].as_expr()==1
            while len(sequence)>=len(divisor):
                top=sequence[-1]
                offset=len(sequence)-len(divisor)
                for k,a in enumerate(divisor):
                    sequence[offset+k]=(sequence[offset+k]-top*a).rem(gp)
                assert sequence.pop().is_zero
            return [value.as_expr() for value in sequence]+[0]*(n-1-len(sequence))

        u=[0,0]+[i*a for i,a in enumerate(d[1:],1)]
        columns=[modulo_O(a) for a in (u,[0]+u,v,[0]+v)]
        minor=Matrix([[column[i] for column in columns] for i in range(4)]).det()
        reduced=Poly(minor,y,modulus=p).rem(gp)
        assert pgcd(gp,reduced).degree()==0
        print(" ",p,"bad-diagonal degree",gp.degree(),"reduced fixed minor",reduced.as_expr())
