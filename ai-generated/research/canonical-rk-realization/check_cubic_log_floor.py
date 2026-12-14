"""Exact, small sanity check of Legendre node counts in the rational bins."""
from fractions import Fraction as F


def variation(n, x):
    # Legendre at t=2x-1, multiplied in degree k by k! b^k.
    t = 2*x-1
    a, b = t.numerator, t.denominator
    previous, here = 1, a
    last, count = 1, 0
    for k in range(1, n+1):
        if here:
            sign = 1 if here > 0 else -1
            count += (sign != last)
            last = sign
        if k < n:
            previous, here = here, (2*k+1)*a*here-(k*b)**2*previous
    return count, here == 0


def roots(n, a, b):
    # This orthogonal-polynomial Sturm sequence counts (a,b].
    va, _ = variation(n, a)
    vb, right_root = variation(n, b)
    return va-vb-right_root


for n in (512, 513, 1024):
    j = 0
    centers = []
    while 16**(j+1) <= n:
        j += 1
        a = F(1,16**j)
        centers.append((a,2*a))
    small = F(64,n*n)
    edges = [(F(0),small),(1-small,F(1))]
    middle = [(F(1,4)+F(10*i,n),F(1,4)+F(10*i+8,n)) for i in range(n//20)]
    counts = [min(roots(n,a,b) for a,b in group) for group in (edges,centers,middle)]
    assert min(counts) >= 3
    assert small <= F(1,8*n) and F(64*(n//64),n*n) <= F(1,n)
    for groups in (centers, middle):
        for i, (a,b) in enumerate(groups):
            if groups is centers:
                assert a/8 >= small and b < 1
                if i:
                    assert b <= groups[i-1][0]/8
            else:
                assert a-F(1,n) > F(1,8) and b <= F(3,4)
                if i:
                    assert groups[i-1][1] < a-F(1,n)
    assert (n-1)+2+n//64 <= 2*n+1
    width = n*j*(n//20)*(1+n//64)
    print(f'n={n}, p={8*n}: min Gauss nodes (ends,scale,middle)={tuple(counts)}, s>={width}')
