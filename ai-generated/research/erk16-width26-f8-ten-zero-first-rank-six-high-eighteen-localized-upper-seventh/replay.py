# Exact dyadic replay. An interval (l,u) represents [l/D,u/D].
from fractions import Fraction
from itertools import combinations

D = 1 << 192

def ceildiv(a, b):
    return -((-a)//b)

def hull(a):
    a = Fraction(a)
    return a.numerator*D//a.denominator, ceildiv(a.numerator*D, a.denominator)

def add(a,b):
    return a[0]+b[0], a[1]+b[1]

def neg(a):
    return -a[1], -a[0]

def mul(a,b):
    v = [x*y for x in a for y in b]
    return min(v)//D, ceildiv(max(v),D)

def sextic(t):
    return 715*t**6 - 1001*t**4 + 385*t*t - 35

def root(lo,hi):
    lo,hi = Fraction(lo,1000),Fraction(hi,1000)
    assert sextic(lo)*sextic(hi)<0
    sign = sextic(lo)>0
    for _ in range(150):
        mid = (lo+hi)/2
        value = sextic(mid)
        if value==0:
            return hull(mid)
        if (value>0)==sign:
            lo=mid
        else:
            hi=mid
    return hull(lo)[0],hull(hi)[1]

positive = [root(363,364),root(677,678),root(899,900)]
one,half,zero = hull(1),hull(Fraction(1,2)),hull(0)
nodes = ([zero] + [mul(half,add(one,neg(u))) for u in positive[::-1]]
         + [half] + [mul(half,add(one,u)) for u in positive])
# The three disjoint positive brackets plus symmetry account for six
# roots of the sextic; the central root belongs to the derivative's u factor.
assert all(nodes[i][1] < nodes[i+1][0] for i in range(len(nodes)-1))
assert nodes[-1][1] < D


from itertools import permutations

def sub(a,b):
    return add(a,neg(b))

def mulfac(p,node):
    ret=[zero]*(len(p)+1)
    for i,v in enumerate(p):
        ret[i]=sub(ret[i],mul(v,node))
        ret[i+1]=add(ret[i+1],v)
    return ret

def I(p,a,j):
    acc=zero
    for i,v in reversed(list(enumerate(p))):
        acc=add(mul(acc,a),mul(v,hull(Fraction(1,i+j+1))))
    out=a
    for _ in range(j):
        out=mul(out,a)
    return mul(out,acc)

def nonzero(z):
    return z[0]>0 or z[1]<0


grid=nodes+[one]
tot=[0,0,0,0,0]
fallback=[]
for T in combinations(range(1,8),4):
    H=[j for j in range(1,8) if j not in T]
    P=[one]
    for j in T:P=mulfac(P,grid[j])
    Q=mulfac(P,one) # sign common in all reflected terms
    for a,b in permutations(H,2):
        L=[I(P,grid[a],j) for j in (1,2)]
        R=[sub(I(Q,one,j),I(Q,grid[b],j)) for j in (0,1)]
        tests=[[(L[0],)],[(R[0],)],
               [(sub(mul(L[1],R[0]),mul(L[0],R[1])),)],
               [(sub(L[1],mul(L[0],x)),i) for i,x in enumerate(grid)],
               [(sub(R[1],mul(R[0],x)),i) for i,x in enumerate(grid)]]
        for i,zz in enumerate(tests):
            tot[i]+=len(zz)
            for u in zz:
                if not nonzero(u[0]):fallback.append((i,T,a,b,u[1:]))
assert tot==[210,210,210,1890,1890] and not fallback, (tot,fallback[:10])
print('fixed Lobatto denominators, clock separation, and each grid avoidance:',tot)
