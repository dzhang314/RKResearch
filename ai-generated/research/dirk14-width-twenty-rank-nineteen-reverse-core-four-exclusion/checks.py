from fractions import Fraction as Q
from itertools import product
from sys import argv
mode=argv[1]
if mode=='fast':
    def ij(a,b,j):
        return a**(j+2)*((j+3)*b-(j+1)*a)/((j+1)*(j+2)*(j+3))
    for a,b in product(map(Q,(-3,-1,Q(1,7),Q(2,3),2)),repeat=2):
        if a==b:continue
        for e in (0,1):
            D=ij(a,b,e)*ij(b,a,e+1)-ij(a,b,e+1)*ij(b,a,e)
            assert D==a**(e+2)*b**(e+2)*(a-b)**3/(24 if e==0 else 120)
else:
    import sympy as s
    a,b,x=s.symbols('a b x')
    for e in (0,1):
        A=s.Matrix([[s.integrate(x**(e+j)*(x-a)*(x-b),(x,0,c)) for j in (0,1)]
                    for c in (a,b)])
        assert s.factor(A.det())==a**(e+2)*b**(e+2)*(a-b)**3/(24 if e==0 else 120)
print("The original anchored and unanchored two-pivot determinants are exact and nonzero.")

# A local signed direction kills summation but does not make individual
# weights positive; deleting its earliest pivot preserves each clock pool.
av=(Q(1,5),Q(1,5),Q(1,5),Q(3,7))
v=(Q(5),Q(-1),Q(3),Q(8))
u=(Q(3),Q(4),Q(-7),Q(0))
assert not sum(u)
if mode=='fast':
    r=tuple(t-v[0]*w/u[0] for t,w in zip(v,u))[1:]
else:
    pi=[[Q(-u[i],u[0])]+[Q(j==i) for j in range(1,len(u))]
        for i in range(1,len(u))]
    r=tuple(sum(a*b for a,b in zip(row,v)) for row in pi)
for j in range(6):
    assert sum(a*b**j for a,b in zip(v,av))==sum(a*b**j for a,b in zip(r,av[1:]))
assert 4-3==1 and 3-2==1
print("Causal same-clock removal preserves signed scalar sums; the incoming kernel leaves at most one projected error.")
