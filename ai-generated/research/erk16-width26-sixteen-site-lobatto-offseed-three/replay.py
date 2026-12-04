from fractions import Fraction as Q
from itertools import combinations,permutations
D=1<<192
def up(a,b):
    return -((-a)//b)
def alg(t):
    return 715*t**6-1001*t**4+385*t*t-35
def const(x):
    q=Q(x)
    return q.numerator*D//q.denominator,up(q.numerator*D,q.denominator)
def root(a,b):
    a,b=Q(a,1000),Q(b,1000)
    assert alg(a)!=0 and alg(b)!=0
    sa=alg(a)>0
    assert sa != (alg(b)>0)
    for _ in range(150):
        c=(a+b)/2
        if (alg(c)>0)==sa:a=c
        else:b=c
    return const(a)[0],const(b)[1]
def add(u,v):
    return u[0]+v[0],u[1]+v[1]
def neg(u):
    return -u[1],-u[0]
def sub(u,v):
    return add(u,neg(v))
def mul(u,v):
    aa=tuple(x*y for x in u for y in v)
    return min(aa)//D,up(max(aa),D)
def scale(u,q):
    return mul(u,const(q))
def nonzero(u):
    return u[0]>0 or u[1]<0
def div(u,v):
    assert nonzero(v)
    return mul(u,(D*D//v[1],up(D*D,v[0])))
def mulfac(p,a,b):
    out=[const(0)]*(len(p)+1)
    for i,x in enumerate(p):
        out[i]=add(out[i],mul(x,b))
        out[i+1]=add(out[i+1],mul(x,a))
    return out
roots=[root(363,364),root(677,678),root(899,900)]
nodes=[const(0)]+[scale(add(const(1),neg(x)),Q(1,2)) for x in roots[::-1]]+[const(Q(1,2))]+[scale(add(const(1),x),Q(1,2)) for x in roots]
def moments(S,a,n):
    p=[const(1)]
    for i in S:
        p=mulfac(p,nodes[a],neg(nodes[i]))
    out=[]
    for k in range(n):
        z=const(0)
        for j,x in enumerate(p):
            z=add(z,scale(x,Q(1,j+k+1)))
        out.append(z)
    return out


# 0 and seven proper interior Lobatto nodes. The literal terminal at 1
# cannot be among the first three positive offseed opens in these counts.
def power(a,j):
    out=const(1)
    for _ in range(j): out=mul(out,a)
    return out
counts=[0,0,0,0]
bad=[]
for r in range(4):
    for seed in combinations(range(8),r):
        if r==3 and 0 not in seed: continue
        opens=[i for i in range(1,8) if i not in seed]
        for X in combinations(opens,3):
            for last in X:
                H=tuple(sorted(set(seed)|{0}|(set(X)-{last})))
                assert len(H)+2<=7
                M=[[mul(u,power(nodes[a],j+1)) for j,u in enumerate(moments(H,a,3))] for a in X]
                det=const(0)
                for perm in permutations(range(3)):
                    s=(-1)**sum(i>j for k,i in enumerate(perm) for j in perm[k+1:])
                    prod=const(s)
                    for i,j in enumerate(perm): prod=mul(prod,M[i][j])
                    det=add(det,prod)
                counts[r]+=1
                if not nonzero(det):bad.append((seed,X,last))
print(counts,'failures',len(bad));print(*bad[:20],sep='\n')
assert counts==[105,525,1050,630]
assert not bad,bad
