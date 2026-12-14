from functools import cache
from math import gcd,prod
from random import Random
from augmented_span import defect_ideal_from_witness, defect_ideals, _graded_bases, _integer_rows, _defect, verify_span

@cache
def trees(n):
    if n == 1:
        return ((),)
    return tuple({tuple(sorted(a+(b,))) for k in range(1,n)
                  for a in trees(k) for b in trees(n-k)})

def brute(A,b,D,n):
    @cache
    def tv(t):
        if not t:
            return [1]*len(b)+[1],1
        values=[tv(u) for u in t]
        u=[(k, [k*sum(a*v[j] for j,a in row) for row in A]+[D*v[-1]]) for v,k in values]
        return [prod(v for v in vs) for vs in zip(*(v for _,v in u))],1+sum(k for k,_ in u)
    return gcd(*(_defect(n,b,D,tv(t)[0]) for t in trees(n)))

r=Random(20261214)
for _ in range(60):
    n=r.randrange(2,6);D=r.randrange(2,42)
    A=[[(j,r.randrange(-4,5)) for j in range(i)] for i in range(n)]
    b=[r.randrange(-5,6) for _ in range(n)]
    expect=[brute(A,b,D,k) for k in range(1,8)]
    assert defect_ideals(7,A,b,D)==expect
    m=r.randrange(16,82)
    red=lambda rows:_integer_rows(rows,n+1,m)
    actual=[gcd(m,*(_defect(k,b,D,v) for v in basis))
            for k,basis in _graded_bases(7,A,D,red)]
    assert actual==[gcd(m,x) for x in expect]
A=[[],[(0,3)],[(0,-3),(1,6)],[(0,6),(1,-3),(2,3)]]
assert verify_span(3,A,[1,2,2,1],6)==[1,1,2]
assert defect_ideals(4,A,[1,2,2,1],6)==[0,0,0,432]
B=[[],[(0,3)],[(0,-6),(1,12)]]
assert defect_ideals(4,B,[151,-296,151],6)==[0,0,8100,432]
assert defect_ideal_from_witness(3,B,[151,-296,151],6,8100)==25
print("60 integer & modular lattices and both ring fixtures match exhaustive rooted-tree evaluation")
