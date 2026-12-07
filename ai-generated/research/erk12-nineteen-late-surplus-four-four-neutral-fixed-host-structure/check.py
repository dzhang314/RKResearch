"""Exact fixed-node guards for the neutral fixed-host suffix theorem."""
from itertools import combinations
from functools import reduce

p=787
def mod(x):
    return x%p
def ev(f,x):
    return reduce(lambda v,y:(v*x+y)%p,f[::-1],0)
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]=(c[i+j]+x*y)%p
    return c
def hull(xs):
    return reduce(lambda f,x:mul(f,[-x,1]),xs,[1])
def J(f,x):
    return sum(a*pow(i+1,-1,p)*pow(x,i+1,p)
               for i,a in enumerate(f))%p
def receipt(vals,n,prod):
    assert len(vals)==n and all(vals),vals
    assert reduce(lambda a,b:a*b%p,vals,1)==prod
R=tuple(x for x in range(p) if ev([-1,20,-120,300,-330,132],x)==0)
assert R==(21,253,394,535,767) and 132%p and 0 not in R and 1 not in R
assert set(R)=={(1-x)%p for x in R}
F=hull((0,)+R)
det=[]
prim=[]
for a in R:
    Fa=hull((0,)+tuple(x for x in R if x!=a))
    prim.append(J(Fa,a))
    for e in R:
        if e!=a:
            det.append((J(Fa,e)*J(F,a)-J(Fa,a)*J(F,e))%p)
receipt(det,20,587)
receipt(prim,5,359)
nums=[(3*x*x-4*x*(t+u)+6*t*u)%p
      for t,u in combinations(R,2) for x in R if x not in (t,u)]
receipt(nums,30,343)
leaders=[]
discs=[]
fixed=[]
for S in combinations(R,3):
    s1=sum(S)%p
    s2=sum(x*y for x,y in combinations(S,2))%p
    P=hull(S)
    for host in R:
        if host in S:
            continue
        pp=ev(P,host)
        assert pp
        h2=host*host%p
        h3=host*h2%p
        A=(h3-6*pp)%p
        B=(h3*(host-s1)+9*host*pp)%p
        C=(h3*(h2-host*s1+s2)-h2*pp)%p
        leaders.append(A)
        discs.append((B*B-4*A*C)%p)
        for x in (0,1)+R:
            fixed.append(ev([C,B,A],x))
receipt(leaders,20,512)
receipt(discs,20,437)
receipt(fixed,140,407)
print('mod787: 20 determinant guards product587; 5 primitives product359')
print('30 ratio guards product343; 20 quadratic leaders product512')
print('20 discriminants product437; 140 fixed evaluations product407')
