from fractions import Fraction as F
from itertools import product
from sys import argv
mode=argv[1] if len(argv)>1 else 'standard'
assert mode in ('standard','direct')
for z,m,e in product(range(8),range(7),range(2)):
    k=6-m+z-e
    if k in (4,5):
        assert 7-z+m==13-k-e and 7<=13-k-e<=9
        assert 4<=k<=5
print('Exact indicator census: 4 or 5 masks and 7, 8 or 9 physically weighted rows.')

# A three-class mask, with an early-late pair crossing the actual cut.
n=8
masks=((1,6),(2,),(3,5))
c=[F(x) for x in (0,2,1,5,3,5,2,9)]
keep=[i for i in range(n) if i not in {K[0] for K in masks}]
assert keep==[0,4,5,6,7]
def reduce(v):
    if mode=='standard':
        return [v[i]-sum(v[K[0]] for K in masks if i in K) for i in keep]
    w=list(v)
    for K in masks:
        a=w[K[0]]
        for i in K: w[i]-=a
    return [w[i] for i in keep]
beta=reduce([F(1)]*n)
assert beta==[1,1,0,0,1]
for z in (0,1,3,6):
    assert reduce([x**z for x in c])==[a*c[i]**z for a,i in zip(beta,keep)]
w=[F(x) for x in (0,7,3,9,4,11,12,15)]
assert reduce(w)[2:4]==[2,5]
j=4
p=[x*(x-c[4]) for x in c]
cut=[sum(p[K[0]] for K in masks if K[0]<=j and i in K) for i in range(n)]
assert cut[5]!=0 and cut[6]!=0
assert all(x==y for x,y in zip(p[:j+1],cut[:j+1]))
print('Actual indicator projection, head-only second rows, and full class clearing across a prefix: exact.')

def mult(a,b):
    c=[F(0)]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b): c[i+j]+=u*v
    return c
def at(p,x):
    return sum(v*x**i for i,v in enumerate(p))
def J(p):
    return [F(0)]+[v/F(j+1) for j,v in enumerate(p)]
def det(P):
    if len(P)==1: return P[0][0]
    return sum((-1)**j*P[0][j]*det([r[:j]+r[j+1:] for r in P[1:]]) for j in range(len(P)))
def rank(P):
    R=[r[:] for r in P]; c=0
    for j in range(len(R[0])):
        r=next((i for i in range(c,len(R)) if R[i][j]),None)
        if r is None: continue
        R[c],R[r]=R[r],R[c]
        R[c]=[x/R[c][j] for x in R[c]]
        for i in range(c+1,len(R)):
            d=R[i][j]
            R[i]=[x-d*y for x,y in zip(R[i],R[c])]
        c+=1
        if c==len(R): return c
    return c
for a,t,u in ((F(1,7),F(1,3),F(8,7)),(F(-4),F(2,3),F(-1,5)),(F(1),F(-1),F(3))):
    for nodes in ((a,t),(a,t,u)):
        V=[F(1)]
        for v in nodes: V=mult(V,[-v,F(1)])
        P=[F(0)]+V
        values=[[at(J([F(0)]*j+P),v) for j in range(3)] for v in nodes]
        if mode=='standard':
            from itertools import combinations
            assert any(det([[row[j] for j in js] for row in values])!=0
                       for js in combinations(range(3),len(nodes)))
        else:
            assert rank(values)==len(nodes)
        if len(nodes)==2:
            q=[F(0),F(0)]+mult(V,V)
            p0=[F(i+1)*v for i,v in enumerate(q[1:])]
            assert len(p0)==6 and all(at(J(p0),v)==0 for v in nodes)
            assert len(mult(P,[F(1),F(0),F(1)]))==6
print('Exact prefix primitive ranks: 2 with a known null line at degree five, 3 at degree six.')
