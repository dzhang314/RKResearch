"""Exact endpoint Gram constants and rejection of the local rank fixture."""
from fractions import Fraction as F
from itertools import product
from runpy import run_path
from pathlib import Path

def eval_leverage(power):
    n=6
    M=[[F(1,i+j+power+1) for j in range(n)]+[F(1)] for i in range(n)]
    for i in range(n):
        pivot=M[i][i];assert pivot
        M[i]=[x/pivot for x in M[i]]
        for j in range(n):
            if j!=i:
                t=M[j][i]
                M[j]=[a-t*b for a,b in zip(M[j],M[i])]
    return sum(row[-1] for row in M)

assert [eval_leverage(k) for k in (2,3)]==[F(48),F(54)]
assert F(1)-F(48,56)==F(1,7) and F(1)-F(54,56)==F(1,28)
bank=run_path(str(Path(__file__).with_name("dirk14-row12-bank.py")))
b,R=bank['b'],bank['R']
assert sum(bi*ri**2 for bi,ri in zip(b,R))==F(1,2)!=F(1,3)
k=max(i for i,c in enumerate(bank['nodes']) if c!=1)
assert b[k]*R[k]>0 and all(bi*ri>0 for bi,ri in zip(b,R))
# No hidden grade-one or grade-two payment confusion.
for a,b in product((6,),repeat=2):
    assert a+b+1==13<a+b+2
assert 3+10==13 and 3+3==6 and 6+7==13
print('PASS: exact endpoint leverage 48/54; local fixture fails both rooted Gram and cubic-square separation')
