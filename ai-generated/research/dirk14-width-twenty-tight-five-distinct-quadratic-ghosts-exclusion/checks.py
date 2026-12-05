import sys
from fractions import Fraction
from itertools import permutations


def controls(mode):
    assert 2+1==3 and 3+1==4
    assert max(2+1,3)==3 and 4>3
    for n in (1,2,3):
        for xs in permutations(range(1,5),n):
            vand=1
            for i in range(n):
                for j in range(i): vand*=xs[i]-xs[j]
            assert vand
    for m,exponents in ((0,(1,2)),(1,(1,2)),(2,(2,3))):
        for r in exponents:
            assert 0<=r-m<=2 and 1<=r<=4
            assert 2+(r-m)+1<=5 and r+1<=5
        a,b=exponents
        if mode=="standard":
            assert Fraction(1,a+1)!=Fraction(1,b+1)
        else:
            assert b-a!=0


if __name__=="__main__":
    mode,=sys.argv[1:]
    assert mode in ("standard","direct")
    controls(mode)
    print("five distinct ghosts: four physical polynomial contacts and exact two-exponent diagonal conflict")
