"""Physical non-C2 insertion and complete original seven-row census."""
from functools import cache
from itertools import combinations_with_replacement, product
from math import prod
from pathlib import Path
from runpy import run_path
from sympy import Matrix, QQ, Rational as Q

root=Path(__file__).resolve().parent.parent
pre=run_path(str(root/"dirk14-degree-seven-moving-first-quiet/replay.py"))
d=pre["fixture"](QQ,QQ(2),QQ(41,10))
O,I=Q(0),Q(1)
oldx=list(map(Q,d["X"]))
oldh=list(map(Q,d["hv"]))
oldA=Matrix([[Q(row[j]) if j<len(row) else O for j in range(6)]for row in d["A"]])
eta=I
A=Matrix.zeros(7,7)
A[1,0]=Q(2,3); A[1,1]=Q(1,3)
ix=[0,2,3,4,5,6]
for i in range(6):
    for j in range(6):
        A[ix[i],ix[j]]=oldA[i,j]
    A[ix[i],1]+=eta*oldh[i]
    A[ix[i],2]-=eta*oldh[i]
X=Matrix(oldx[:1]+[I]+oldx[1:])
V=lambda j:Matrix([v**j for v in X])
h=A*V(2)-V(3)/3
g=A*X-V(2)/2
assert list(X)==list(map(Q,("0","1","1","2","13776/4465","41/10","41/10")))
assert A*V(0)==X and g==Matrix([O,-Q(1,6),O,O,O,O,O])
assert h==Matrix(oldh[:1]+[O]+oldh[1:])
assert A*g==g/3-eta*h/6
assert all(A[i,j]==0 for i in range(7)for j in range(i+1,7))
assert A[2,1]==Q(1,6) and (A*g)[2]!=0
assert A*g!=g/3
print("Inserted physical clock-1 anchor has actual nonzero quadratic defect; its earlier tap feeds all four live old heights.")

for j in range(6):
    assert (A*V(j))[ix,:]==oldA*Matrix([a**j for a in oldx])
for j in range(3):
    u=h.multiply_elementwise(V(j))
    assert (A*u)[ix,:]==oldA*Matrix([a**j*h0 for a,h0 in zip(oldx,oldh)])-eta*oldh[1]*Matrix(oldh)
print("All six scalar column reads and three marked shifts exactly preserved on the actual off-anchor rows.")

@cache
def parts(n,k=1):
    return [()] if not n else [(j,*p)for j in range(k,n+1)for p in parts(n-j,j)]
reads,fac,levels=[],[],[[]]
F=[[]for _ in range(8)]
for n in range(1,8):
    levels.append([])
    for p in parts(n-1):
        for f in product(*[combinations_with_replacement(levels[k],p.count(k))for k in sorted(set(p))]):
            cs=[i for u in f for i in u]
            a=n*prod(fac[i]for i in cs)
            v=Matrix([prod((reads[j][i]for j in cs),start=I)for i in range(7)])
            e=v-Q(n,a)*V(n-1)
            for j in range(n,8):F[j].append(e)
            assert e[0]==e[6]==0
            levels[n].append(len(fac)); fac.append(a); reads.append(A*v)
assert len(fac)==85
basis=[g]+[h.multiply_elementwise(V(j))for j in range(4)]
assert [Matrix.hstack(*F[i]).rank()for i in range(3,8)]==list(range(1,6))
for i in range(3,8):
    assert Matrix.hstack(*F[i],*basis[:i-2]).rank()==i-2
assert Matrix.hstack(*[V(j)for j in range(8)],*basis[:4]).rank()==7
assert g.multiply_elementwise(h)==Matrix.zeros(7,1) and g.multiply_elementwise(g)==-g/6
print("All 85 original rooted profiles give exact ranks 1/2/3/4/5, two genuine quiet coordinates, and rank-seven degree-seven decoder restriction.")
