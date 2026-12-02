"""Original chronological weighted words on a literal local after-three prefix."""
from fractions import Fraction as Q
from math import prod

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def ev(p,x):
    a=Q(0)
    for y in reversed(p):
        a=a*x+y
    return a

def solve(A,v):
    B=[list(r)+[x]for r,x in zip(A,v)]
    n=len(B)
    assert all(len(r)==n+1 for r in B)
    for i in range(n):
        j=next(j for j in range(i,n)if B[j][i]!=0)
        B[i],B[j]=B[j],B[i]
        a=B[i][i]
        B[i]=[x/a for x in B[i]]
        for j in range(i+1,n):
            a=B[j][i]
            B[j]=[x-a*y for x,y in zip(B[j],B[i])]
    a=[]
    for i in reversed(range(n)):
        a=[B[i][-1]-dot(B[i][i+1:-1],a)]+a
    assert [dot(r,a)for r in A]==list(v)
    return a

def fit(x,y):
    return solve([[v**k for k in range(len(x))]for v in x],y)

# The pure polynomial normalization of s is not a claim that it is the old Euler.
Z,O=Q(0),Q(1)
s,t,w,x=Q(2,5),Q(1,5),Q(3,10),Q(3,5)
Y=[Z,O,s,t,w,Z,x]
D=[Z,-Q(1,2),Z,Z,Z,Z,Z]
G=[O,O,Q(4,9),Q(2),-Q(11,9)]
R=[Z,Z]+[O/g for g in G]
Co=lambda k:[y**k for y in Y]
E=lambda y:(4*s-6)*F(y)/3
F=lambda y:-s*y/4
L=[[],[O]]

def append(k,p):
    a=[Y[k]-sum(p)]+p
    assert len(a)==k and sum(a)==Y[k]
    L.append(a)

append(2,[s*s/2])
b=t*t*(3*s-2*t)/(2*s)
append(3,[b,(t*t/2-b)/s])
low=[Co(1),Co(2),D,Co(3),R]
def constrained(i,targets):
    append(i,solve([r[1:i] for r in low[:len(targets)]],targets))

def first_three(y,g):
    return [y*y/2,y**3/3+E(y)/g,F(y)/g]
constrained(4,first_three(w,G[2]))
A=fit(Y[2:5],[g*(dot(row,Co(3))-y**4/4)for row,y,g in zip(L[2:5],Y[2:5],G[:3])])
assert A[0]==-s**4/16
constrained(5, first_three(Z,G[3])+[A[0]/G[3]])
assert all(L[5][j]!=0 for j in (2,3,4)) and L[5][1]==0
# An actual zero's read of R vacates the fifth scalar equation at the fourth nonzero.
T=fit(Y[2:6],[g*dot(row,R)for row,g in zip(L[2:6],G[:4])])
constrained(6,first_three(x,G[4])+[x**4/4+ev(A,x)/G[4],ev(T,x)/G[4]])
assert L[6][5]!=0

# Verify the real low donor frame, actual decoder and all original words.
active=range(2,7)
G4=[dot(r,Co(3))-y**4/4 for r,y in zip(L,Y)]
F4=[dot(r,D) for r in L]
assert all(G[i-2]*F4[i]==F(Y[i])for i in active)
assert F4[5]==0 and G4[5]!=0
assert G4[5]*G[3]==-s**4/16
frame=[F4,[a*b for a,b in zip(Y,F4)],G4]
for j in range(3):
    C=solve([[G[i-2]*p[i] for p in frame] for i in (2,3,5)],
            [Y[i]**j for i in (2,3,5)])
    raw=[dot(C,v)for v in zip(*frame)]
    fix=2*raw[1]
    assert [x+fix*d for d,x in zip(D,raw)]==[r*y**j for r,y in zip(R,Y)]
# Recorded lower/upper paths are independently evaluated on the literal rows.
def ordinary(level,v,p):
    q=[g*(v[i]-ev(p,Y[i]))for i,g in zip(active,G)]
    if level<3:
        assert q==[Z]*5
    else:
        m=level-1
        a=fit(Y[2:2+m],q[:m])
        assert [ev(a,Y[i])for i in active]==q
    if level==5:
        return 1
    return 1+ordinary(level+1,[a*b for a,b in zip(Y,v)],[Z]+p)+ordinary(
        level+1,[dot(row,v)for row in L],[Z]+[a/(j+1)for j,a in enumerate(p)])
assert ordinary(0,[O]*len(Y),[O])==63
print('Literal old Euler and five active scalars; true quartic-only zero has receiving and outgoing taps')
print('All 63 original reverse words through five satisfy the exact plain cofactor cutoff')
print('Actual rank-three quartic scalar frame and R,YR,Y²R use the true old d correction')
print('Chronological prefix only; no scalar rule or complete Runge–Kutta order inferred')
