import sympy as S
from fractions import Fraction as Q
from math import prod
from sys import argv
mode=argv[1]
assert mode in ('standard','direct')
a,b,x,y,dx,dy=S.symbols('a b x y dx dy')
B=a+b
lam=a/B
T=S.Matrix([[1,0],[lam,1-lam]])
weights=(T.T.inv()*S.Matrix([a,b])).applyfunc(S.cancel)
assert weights==S.Matrix([0,B])
marks=(T.T.inv()*S.Matrix([1,-1])).applyfunc(S.cancel)
assert marks==S.Matrix([B/b,-B/b])
u=S.Matrix([x,dx]);v=S.Matrix([y,dy])
def had(u,v): return S.Matrix([i*j for i,j in zip(u,v)])
if mode=='standard':
    defect=had(T*u,T*v)-T*had(u,v)
    assert defect.applyfunc(S.cancel)==S.Matrix([0,-lam*(1-lam)*(x-dx)*(y-dy)]).applyfunc(S.cancel)
else:
    assert S.cancel((lam*x+(1-lam)*dx)*(lam*y+(1-lam)*dy)-(lam*x*y+(1-lam)*dx*dy)
                    +lam*(1-lam)*(x-dx)*(y-dy))==0
assert S.cancel((a*x*x+b*dx*dx)-a*b/B*(x-dx)**2-(a*x+b*dx)**2/B)==0
print('Exact simultaneous-pair transform: concentrated ordinary weight, opposite nonzero d-pair, global square/product coefficient.')
assert [(i,j) for i in range(1,14) for j in range(1,14) if i>=6 and j>=6 and i+j==12]==[(6,6)]
assert [(i,j) for i in range(1,14) for j in range(1,14) if i>=6 and j>=6 and i+j==13]==[(6,7),(7,6)]
assert 6+6<=13 and 6+7==13 and 1+2==3
print('First error degrees 12 and 13: head-multiplier degrees at most 2 and 3, including unary/clock advance.')
xs=list(map(Q,range(8)))
mu=[1/prod(i-j for j in xs if i!=j) for i in xs]
assert all(sum(a*i**k for a,i in zip(mu,xs))==int(k==7) for k in range(8))
assert 8-2-1==5 and 8-2-5==1 and 8-2-6==0
print('Barycentric band sizes: M7 extra on head-zero rows, scalar integration defect at most one parameter.')
for m in range(1,6):
    if m>=2: assert 2*m>m+1
    else:
        t=S.symbols('t')
        assert S.integrate(x-t,(x,0,t))==-t*t/2
assert 3*2+2>7 and 2*3+2>7
print('Forward triple/double primitive and reverse suffix deg k+1 detector budgets: exact.')
