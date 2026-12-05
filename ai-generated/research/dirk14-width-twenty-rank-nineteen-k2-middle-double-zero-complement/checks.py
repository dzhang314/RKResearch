from itertools import permutations
from math import comb, isqrt
import sys


def run(mode):
    L = [(-1)**j*comb(7,j)*comb(7+j,j) for j in range(8)]
    data = (
        (643,(69,101,265,322,379,543,575)),
        (1321,(86,267,486,661,836,1055,1236)),
        (2819,(492,824,1107,1410,1713,1996,2328)),
    )
    for p,expected in data:
        assert all(p%j for j in range(2,isqrt(p)+1)) and L[-1]%p
        assert all(p%j for j in (2,3,4,6,12))
        ev = lambda q,x:sum(y*pow(x,j,p) for j,y in enumerate(q))%p
        roots = tuple(x for x in range(p) if ev(L,x)==0)
        assert roots == expected and 0 not in roots
        assert all(ev([j*L[j] for j in range(1,8)],z) for z in roots)
        n = 0
        for a,b in permutations(roots,2):
            assert (a-3*b)%p and (3*a-b)%p
            if mode == "standard":
                assert (a*a-b*b)%p
            else:
                q = lambda z,k:z*pow(k%p,-1,p)%p
                ha = q(-a*a,2)
                hb = q(b*b*(3*a-b),2*(a-3*b))
                J = lambda x: q(x**4,4)-q((a+b)*x**3,3)+q(a*b*x*x,2)
                assert (a*ha*J(b)-b*hb*J(a))%p
            n += 1
        assert n == 42


if __name__ == "__main__":
    mode, = sys.argv[1:]
    assert mode in ("standard","direct")
    run(mode)
    print("first-two weighted intercept: 42 ordered Gauss roles and all denominators at 643, 1321 and 2819")
