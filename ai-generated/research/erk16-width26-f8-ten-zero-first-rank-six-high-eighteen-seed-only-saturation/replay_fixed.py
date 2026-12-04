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

counts=[]
for origin in ('seed','offseed'):
    count=0
    for d in (range(1,5) if origin=='seed' else range(1,4)):
        for J in combinations(range(8),d):
            if (0 in J)!=(origin=='seed'):
                continue
            for a,b in permutations([i for i in range(1,8) if i not in J],2):
                P=mulfac([one],nodes[a])
                for j in J:
                    P=mulfac(P,nodes[j])
                k=0 if origin=='seed' else 1
                L=[[I(P,nodes[i],k+j) for j in range(2)] for i in (a,b)]
                det=sub(mul(L[0][0],L[1][1]),mul(L[0][1],L[1][0]))
                assert nonzero(det),(origin,J,a,b,det)
                count+=1
    counts.append(count)
assert counts==[1092,1050]
print("fixed Lobatto two forward rows:",counts)

counts=[]
for d in (5,4):
    count=0
    for J in combinations(range(8),d):
        if d==4 and 0 in J:
            continue
        Q=mulfac([one],one) # minus the intended (1-X) factor
        for j in J:
            Q=mulfac(Q,nodes[j])
        for a in range(1,8):
            if a in J:
                continue
            v=sub(I(Q,one,0),I(Q,nodes[a],0))
            assert nonzero(v),(J,a,v)
            count+=1
    counts.append(count)
assert counts==[147,105]
print("fixed Lobatto right primitive:",counts)
