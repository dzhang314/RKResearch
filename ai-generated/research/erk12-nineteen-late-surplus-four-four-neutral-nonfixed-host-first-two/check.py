"""Exact 300 stationary-host/three-fixed-receiver norm gates."""
from itertools import combinations
from fractions import Fraction
from functools import reduce
p=787
def trim(a):
    a=list(a)
    while len(a)>1 and not a[-1]:
        a.pop()
    return a
def add(a,b):
    return trim([((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%p for i in range(max(len(a),len(b)))])
def scale(a,k):
    return trim([v*k%p for v in a])
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]=(c[i+j]+x*y)%p
    return trim(c)
def rem(a,b):
    a=trim(a)
    while any(a) and len(a)>=len(b):
        q=a[-1]*pow(b[-1],-1,p)%p
        d=len(a)-len(b)
        for j,v in enumerate(b):
            a[d+j]=(a[d+j]-q*v)%p
        a=trim(a)
    return a
def ev(a,x):
    s=0
    for v in a[::-1]:
        s=(s*x+v)%p
    return s
def hull(R):
    return reduce(mul,([(-r)%p,1] for r in R),[1])
def J(a):
    return [0]+[v*pow(i+1,-1,p)%p for i,v in enumerate(a)]
R=(0,)+tuple(a for a in range(p) if ev([-1,20,-120,300,-330,132],a)==0)
assert R==(0,21,253,394,535,767)
Hinv=((450,-4200,12600,-15120,6300),
      (-4200,44100,-141120,176400,-75600),
      (12600,-141120,470400,-604800,264600),
      (-15120,176400,-604800,793800,-352800),
      (6300,-75600,264600,-352800,158760))
for i in range(5):
    for j in range(5):
        assert sum(Fraction(Hinv[k][j],i+k+2) for k in range(5))==int(i==j)
def Rk(x):
    return [sum(pow(x,i+1,p)*Hinv[i][j] for i in range(5))%p for j in range(5)]
def det3(A):
    a,b,c=A
    return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]))%p
def norm(D,H):
    cols=[]
    for j in range(3):
        a=rem([0]*j+D,H)
        cols.append(a+[0]*(3-len(a)))
    return det3(list(map(list,zip(*cols))))
JF=J(hull(R))
n=0
product=1
for P in combinations(R,3):
    Q=[x for x in R if x not in P]
    Ppoly=hull(P)
    Hp=add(scale(Ppoly,2),mul([p-1,1],[(i+1)*v%p for i,v in enumerate(Ppoly[1:])]))
    assert len(Hp)==4 and Hp[-1]==5
    for a in Q:
        if a==0:
            continue
        I=J(hull(x for x in R if x!=a))
        for e,f in combinations([x for x in R if x not in (0,a)],2):
            X=[e,f,a]
            u=[ev(I,x) for x in X]
            v=[ev(JF,x) for x in X]
            r=[Rk(x) for x in X]
            D=[det3([[u[k],v[k],r[k][j]] for k in range(3)]) for j in range(5)]
            q=norm(D,Hp)
            assert q,(P,a,e,f)
            product=product*q%p
            n+=1
assert n==300 and product==644
print('mod 787 six distinct fixed nodes (0,21,253,394,535,767), 300 stationary-host three-receiver determinants nonzero, product644.')
