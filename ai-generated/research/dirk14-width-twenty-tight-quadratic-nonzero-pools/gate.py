from fractions import Fraction as Q
from itertools import combinations, product
import sys
mode=sys.argv[1]
assert mode in ("fast","direct")
if mode=="fast":
    rows=[(r,n,20-2*n) for r in range(2,8) for n in range(r+6,11)]
    tests=[(n,7-(20-2*n)) for n in (8,9,10)]
else:
    rows=sorted((r,n,20-2*n) for n,r in product(range(8,11),range(2,8)) if n-r>=6)
    tests=[(n,min(7-l for l in range(21) if l<=20-2*n)) for n in range(8,11)]
assert rows==[(2,8,4),(2,9,2),(2,10,0),(3,9,2),(3,10,0),(4,10,0)]
assert tests==[(8,3),(9,5),(10,7)]
assert [(n,r) for r,n,_ in rows if n<9]==[(8,2)]
assert 20-2*8-3==1 and 7-1==6 and 20-2*8==4 and 4-3==1
print("Zero-pool head label, distinct dirty label and clean row budgets:",rows)
print("Lower b-mass overlap by dirty label count:",tests)
print("Eight-label refund after F4: 3 ghosts leave at most 1 b-live clean row; F5 fits exactly 4 axes.")

def mul(a,b):
    acc={}
    for (i,j),p in a.items():
        for (k,l),q in b.items():
            s=(i+k,j+l)
            acc[s]=acc.get(s,Q(0))+p*q
    return {k:z for k,z in acc.items() if z}
def diff(a,b):
    s=dict(a)
    for k,z in b.items():
        s[k]=s.get(k,Q(0))-z
    return {k:z for k,z in s.items() if z}
def chosen_primitive(base, first):
    # Sum X(X-a)(X-t)*X^base at endpoint a or t.
    if mode=="fast":
        coefficients={0:{(1,1):Q(1)},1:{(1,0):Q(-1),(0,1):Q(-1)},2:{(0,0):Q(1)}}
        out={}
        for deg,ps in coefficients.items():
            bias=2+base+deg
            for (u,v),z in ps.items():
                k=(u+bias,v) if first else (u,v+bias)
                out[k]=out.get(k,Q(0))+z/bias
        return {k:z for k,z in out.items() if z}
    k=base+2
    # Integrate after scaling X=aZ or tZ. The matching
    # endpoint factor contributes Z-1 independently.
    a=Q(1,k+2)-Q(1,k+1)
    b=Q(1,k)-Q(1,k+1)
    return {(k+2,0):a,(k+1,1):b} if first else {(0,k+2):a,(1,k+1):b}
det=diff(mul(chosen_primitive(0,True),chosen_primitive(1,False)),
         mul(chosen_primitive(0,False),chosen_primitive(1,True)))
expect={(6,3):Q(1,120),(5,4):Q(-1,40),(4,5):Q(1,40),(3,6):Q(-1,120)}
assert det==expect
print("Exact detector determinant: -a^3 t^3 (t-a)^3/120.")
print("Width-20 tight nonterminal quadratic zero-pool exclusion: exact checks PASS.")
