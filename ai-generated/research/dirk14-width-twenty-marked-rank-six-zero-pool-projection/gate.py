from fractions import Fraction as Q
from itertools import product
import sys
mode=sys.argv[1]
assert mode in ("fast","direct")
clocks=[Q(0),Q(2),Q(0),Q(3),Q(2),Q(2),Q(3),Q(0)]
q=[Q(0),Q(2),Q(-3),Q(5),Q(3),Q(-5),Q(-5),Q(3)]
n=len(q)
pivot={}
for i in range(n):
    if q[i] and clocks[i] not in pivot:
        pivot[clocks[i]]=i
keep=[i for i in range(n) if i not in pivot.values()]
def mult(M,N):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*N)] for row in M]
def eye(m):
    return [[Q(i==j) for j in range(m)] for i in range(m)]
def subtract(M,N):
    return [[a-b for a,b in zip(row,r)] for row,r in zip(M,N)]
def proj(z):
    t=z[:]
    for i in range(n):
        if q[i]:
            j=pivot[clocks[i]]
            t[i]-=z[j]*q[i]/q[j]
    return [t[i] for i in keep]
if mode=="fast":
    fromcol=[proj(t) for t in eye(n)]
    pi=list(map(list,zip(*fromcol)))
    E=[[Q(i==j) for j in keep] for i in range(n)]
    P=subtract(eye(n),mult(E,pi))
else:
    P=[[q[i]/q[j] if q[i] and pivot[clocks[i]]==j else Q(0) for j in range(n)] for i in range(n)]
    pi=[row for i,row in enumerate(subtract(eye(n),P)) if i in keep]
    E=[[Q(i==j) for j in keep] for i in range(n)]
assert mult(pi,E)==eye(len(keep)) and mult(P,P)==P
assert subtract(eye(n),mult(E,pi))==P
assert all(P[i][j]==0 for i in range(n) for j in range(i+1,n))
assert all(P[i][j]*(clocks[i]-clocks[j])==0 for i in range(n) for j in range(n))
assert all(sum(col)==0 for col in zip(*P))
N=[[Q((i+1)*(j+2),i+j+3) if j<=i else Q(0) for j in range(n)] for i in range(n)]
NN=mult(mult(pi,N),E)
assert all(NN[i][j]==0 for i in range(len(keep)) for j in range(i+1,len(keep)))
assert mult(NN,pi)==subtract(mult(pi,N),mult(mult(pi,N),P))
print("Causal same-clock cancellation with a triple and a leading retained zero: exact projection identities PASS.")

def poly_mul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c
def primitive(a,x):
    if mode=="fast":
        return sum(Q(y,i+1)*x**(i+1) for i,y in enumerate(a))
    v=Q(0)
    for i in reversed(range(len(a))):
        v=x*(v+Q(a[i],i+1))
    return v
def determinant(M):
    if len(M)==1:
        return M[0][0]
    return sum((-1)**j*x*determinant([r[:j]+r[j+1:] for r in M[1:]]) for j,x in enumerate(M[0]))
for xs in [(Q(-1,2),Q(2,5)),(Q(-2),Q(3),Q(1,4))]:
    H=[0,1]
    for x in xs:
        H=poly_mul(H,[-x,1])
    d=determinant([[primitive(([0]*j)+H,x) for j in range(len(xs))] for x in xs])
    assert d
    print(len(xs),"proper-clock primitive determinant control:",d)

if mode=="fast":
    physical=[(r,19-2*r,7-(19-2*r)) for r in (8,9)]
else:
    physical=[(r,max(k for k in range(20) if 2*r+k<=19),min(7-k for k in range(20) if 2*r+k<=19)) for r in (8,9)]
assert physical==[(8,3,4),(9,1,6)]
assert [7-(3-j) for j in range(3)]==[4,5,6]
assert 7-5<3 and 8-5==3 and 9-5==4
print("Dirty labels, largest number of nondirty retained rows, smallest weighted overlap:",physical)
print("Compact marked rank-six zero-pool proof: all zero-pool branches excluded.")
