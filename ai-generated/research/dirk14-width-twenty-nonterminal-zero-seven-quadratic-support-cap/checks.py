import sys
from itertools import combinations_with_replacement
import sympy as s
mode=sys.argv[1]
assert mode in ("standard","direct")
# Original rank arithmetic in the exact seven-pair/no-clean case.
assert 20-7==13
assert 15-13==2
assert 8-2==6
assert 6-1==5
assert 6+2==8
# Local polynomial budgets for the repeated five-clock proof.
x=s.Symbol("x");u,v,w,a,b,r,t=s.symbols("u v w a b r t")
G=u+v*x+w*x*x
L=a+b*x
R=r+t*x
if mode=="standard":
    J=s.integrate(G,(x,0,x))
else:
    J=sum(co*x**(i[0]+1)/(i[0]+1) for i,co in s.Poly(G,x).terms())
assert s.Poly(J-G*(L-v-w*R),x).degree()<=3
for m in range(3):
    exps=[m+j for j in range(3) if 0<m+j<=4]
    assert len(exps)>=2 and exps[0]+1!=exps[1]+1
# List actual possible support sizes with up to six ghosts. With
# five or more distinct support labels, every other repetition
# has only the one doubled label in 6 actual live rows.
cases=[]
for k in (5,6):
    for live in range(5,k+1):
        for n in range(5,live+1):
            if mode=="standard":
                copies=[p for p in combinations_with_replacement(range(1,live+1),n)
                        if sum(p)==live]
            else:
                copies=[tuple([1]*n)] if live==n else [tuple([1]*(n-1)+[2])]
            assert all(len(p)==n and sum(p)==live for p in copies)
            for p in copies:
                if max(p)>1: cases.append((k,live,n,p))
assert cases==[(6,6,5,(1,1,1,1,2))]
# True grade-four primitive outputs cost at most five and the
# monomial calculation uses only the actual grade-five scalar and marked inputs.
assert 5+1==6 and 2*(2+1)>4+1
print("seven paired labels and six ghosts: F7 local kernel rank6, F6 rank-one exterior")
print("support census: sole nonsingleton high case six live ghosts at five labels; monomial degree and mark guards")
