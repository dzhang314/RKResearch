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

def moment(J, a):
    # Divide the target integral by a^2 using X=a*t.
    # Compute integral_0^1 t * product(a*t-x_i) dt.
    p = [one]
    for i in J:
        q = [zero]*(len(p)+1)
        for j,b in enumerate(p):
            q[j] = add(q[j],mul(b,neg(nodes[i])))
            q[j+1] = add(q[j+1],mul(b,nodes[a]))
        p=q
    acc=zero
    for j,b in enumerate(p):
        acc=add(acc,mul(b,hull(Fraction(1,j+2))))
    return acc

counts=[]
for degree in range(1,6):
    checked=0
    for J in combinations(range(8),degree): # J never contains literal endpoint 1
        for a in range(1,8): # first positive live offseed is a proper node
            if a in J:
                continue
            interval=moment(J,a)
            assert interval[0]>0 or interval[1]<0, (J,a,interval)
            checked+=1
    counts.append(checked)
assert counts==[49,147,245,245,147]
print(counts, 'verified',sum(counts))
