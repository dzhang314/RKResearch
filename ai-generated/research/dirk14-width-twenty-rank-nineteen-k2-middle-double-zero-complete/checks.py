from itertools import combinations
from math import comb, isqrt, prod
import sys


def test(mode):
    L = [(-1)**j*comb(7,j)*comb(7+j,j) for j in range(8)]
    data = (
        (673,(122,129,309,337,365,545,552)),
        (1321,(86,267,486,661,836,1055,1236)),
        (2819,(492,824,1107,1410,1713,1996,2328)),
        (3877,(55,530,989,1939,2889,3348,3823)),
    )
    for p,expected in data:
        assert all(p%j for j in range(2,isqrt(p)+1))
        assert L[-1]%p and all(p%j for j in range(2,7))
        ev = lambda f,x:sum(u*pow(x,j,p) for j,u in enumerate(f))%p
        roots=tuple(x for x in range(p) if ev(L,x)==0)
        assert roots==expected and 0 not in roots and 1 not in roots
        assert all(ev([j*L[j] for j in range(1,8)],x) for x in roots)
        count=0
        for triple in combinations(roots,3):
            for d in roots:
                xs=(*triple,1,d)
                if mode=="standard":
                    A=[1]
                    for x in xs:
                        B=[0]*(len(A)+1)
                        for j,u in enumerate(A):
                            B[j]-=u*x
                            B[j+1]+=u
                        A=[u%p for u in B]
                    value=sum(u*pow(d,j+1,p)*pow(j+1,-1,p) for j,u in enumerate(A))%p
                else:
                    y=0
                    for j in range(5,-1,-1):
                        a=(-1)**(5-j)*sum(prod(x) for x in combinations(xs,5-j))
                        y=(d*y+a*pow(j+1,-1,p))%p
                    value=d*y%p
                assert value
                count+=1
        assert count==245


if __name__=="__main__":
    mode, = sys.argv[1:]
    assert mode in ("standard","direct")
    test(mode)
    print("first forward weighted Gauss primitive: all 35 triples x 7 targets at 673, 1321, 2819 and 3877")
