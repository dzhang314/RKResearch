"""Independent standard-library integral expansion and cubic companion-determinant unit, over the integers."""
from ast import literal_eval
from itertools import permutations,combinations
from math import prod
from pathlib import Path
import re
S=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'
def read(n):return (S/(n+'.lean')).read_text()
def get(p,n):return literal_eval(re.search(r'def '+n+r' : (?:ZP|List Int) := (\[[^\n]+\])',p).group(1))
def num(p,n):return int(re.search(r'def '+n+r' : ℤ := (-?[0-9]+)',p).group(1))
def trim(p):
    a=list(p)
    while a and a[-1]==0:a.pop()
    return a
def plus(*vs):return trim(sum((v[i] if i<len(v) else 0 for v in vs),0) for i in range(max(map(len,vs),default=0)))
def times(p,q):
    if not p or not q:return []
    a=[0]*(len(p)+len(q)-1)
    for i,u in enumerate(p):
        for j,v in enumerate(q):a[i+j]+=u*v
    return trim(a)
def mult(*vs):
    p=[1]
    for q in vs:p=times(p,q)
    return p
def sc(n,p):return trim(n*v for v in p)
def exact_cut(p,d):
    p=trim(p);slots=0
    while len(p)>=len(d):
        coef,r=divmod(p[-1],d[-1]);assert not r
        off=len(p)-len(d);p=plus(p,[0]*off+sc(-coef,d));slots=max(slots,off+1)
    assert not p
    return slots
def determinant(cols):
    return plus(*(sc((-1)**sum(perm[i]>perm[j] for i in range(3) for j in range(i+1,3)),
                      mult(*(cols[i][perm[i]] for i in range(3)))) for perm in permutations(range(3))))
D=get(read('SDIRK8DepthSevenRealDiagonals'),'d42')
c=read('SDIRK8FortyTwoClockData');S0=num(c,'carrierScale')
cs=[literal_eval(x) for x in re.findall(r'^  \| [0-3_] => (\[[^\n]+\])',c,re.M)]
assert len(cs)==5
data=read('SDIRK8SevenNodalData');u=num(data,'qScale');q=[get(data,'r'+str(j)) for j in range(3)]
invdoc=read('SDIRK8SevenNodalNormUnit');inv=get(invdoc,'invNorm');V=num(invdoc,'normUnit')
# Select the scalar contribution at each of the five slots directly.
# Every unselected factor contributes S*y; each selected contributes c'_num-S.
M=[[] for j in range(3)]
for k in range(6):
    for picked in combinations(cs,k):
        pc=mult(*(plus(a,[-S0]) for a in picked))
        for j in range(3):
            assert 840%(j+6-k)==0
            M[j]=plus(M[j],sc(S0**(5-k)*(840//(j+6-k)),pc))
qraw=[plus(M[2],[0]+sc(-8,M[1]),[0,0]+sc(10,M[0])),plus([0]+M[1],[0,0]+sc(-7,M[0])),[0,0]+M[0]]
cut=[exact_cut(plus(a,sc(-u,b)),D)for a,b in zip(qraw,q)]
assert cut==[126]*3 and u!=0
a,b,c=q
Mcols=[[a,b,c],[sc(-4,c),plus(a,sc(-3,c)),plus(b,sc(6,c))],
       [plus(sc(-4,b),sc(-24,c)),plus(sc(-3,b),sc(-22,c)),plus(a,sc(6,b),sc(33,c))]]
norm=determinant(Mcols);last=exact_cut(plus(times(norm,inv),[-V]),D)
assert last==123 and V.bit_length()==2416 and len(norm)-1==123
print('32 literal nodal subset terms; three degree-167 polynomial differences divisible over Z, quotient slots',*cut)
print('literal companion determinant of degree 123 and its inverse: 123 exact integer quotient slots, nonzero constant bits',V.bit_length())
def ev(p,x,m):return sum(a*pow(x,i,m) for i,a in enumerate(p))%m
for p,g,expected in [(101,17,[79,10,17,1]),(103,3,[26,13,19,41])]:
    assert ev(D,g,p)==0
    roots=[(1-ev(t,g,p)*pow(S0,-1,p))%p for t in cs]
    inte=[0]*3
    for k in range(6):
        ej=sum(prod(A) for A in combinations(roots,k))%p
        for j in range(3):inte[j]=(inte[j]+(-1)**k*ej*pow(j+6-k,-1,p))%p
    a=(inte[2]-8*g*inte[1]+10*g*g*inte[0])%p;b=(g*inte[1]-7*g*g*inte[0])%p;c=g*g*inte[0]%p
    norm=(a*(a-3*c)*(a+6*b+33*c)+(-4*c)*(-3*b-22*c)*c+(-4*b-24*c)*b*(b+6*c)
          -(-4*b-24*c)*(a-3*c)*c-(-4*c)*b*(a+6*b+33*c)-a*(-3*b-22*c)*(b+6*c))%p
    assert [a,b,c,norm]==expected
    print('finite controls',p,g,'unscaled nodal coefficients and determinant',*expected)
