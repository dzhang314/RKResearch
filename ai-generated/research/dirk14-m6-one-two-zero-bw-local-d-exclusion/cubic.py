#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import isqrt, prod
from sys import argv

D=(1,-27,225,-825,1485,-1287,429)
PLACES={1237:1040,1361:1342,202751:127942,202987:197010}

def det(rows):
    return sum((-1)**sum(s[i]>s[j] for i in range(3) for j in range(i+1,3))
               *prod(rows[i][s[i]] for i in range(3)) for s in permutations(range(3)))

def ip(a,b,x,m):
    # Literal coefficient integration in Q, without a modular conjugate or
    # division by an unknown stage parameter.
    return Q(x**(4+m),4+m)-Q((a+b)*x**(3+m),3+m)+Q(a*b*x**(2+m),2+m)

def work():
    for p,want in PLACES.items():
        assert all(p%d for d in range(2,isqrt(p)+1)) and 1440%p and D[-1]%p
        roots=[]
        for x in range(p):
            if argv[1:] == ["direct"]:
                v=sum(t*pow(x,k,p) for k,t in enumerate(D))
            else:
                v=0
                for t in D[::-1]: v=(v*x+t)%p
            if v%p==0: roots.append(x)
        assert len(roots)==6 and not {0,1}&set(roots)
        S=roots+[1]
        values=[]
        for a,b in combinations(S,2):
            for z in S:
                if z==a or z==b: continue
                f=z*(a*a+b*b-4*a*b)+a*b*(a+b)
                if argv[1:] == ["direct"]:
                    for a1,b1 in ((a,b),(b,a)):
                        d=det([(ip(a1,b1,x,0),x*ip(a1,b1,x,0),ip(a1,b1,x,1)) for x in (a1,b1,z)])
                        den=Q(a1**3*b1**3*z*z*(z-a1)*(a1-b1)*(z-b1),1440)
                        assert den and d/den==f
                assert f%p
                values.append(f%p)
        assert len(values)==105 and prod(values)%p==want
        print(f"{p}: 105 fixed bracket values; both first-two orders, no endpoint collision; product {want}")
if __name__=="__main__": work()
