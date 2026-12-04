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


nodes += [one]

def mulfac(p,a,b):
    out=[zero]*(len(p)+1)
    for i,v in enumerate(p):
        out[i]=add(out[i],mul(v,b))
        out[i+1]=add(out[i+1],mul(v,a))
    return out

counts=[]
for degree in range(1,5):
    count=0
    for J in combinations(range(8),degree):
        for a in range(1,8):
            if a in J:
                continue
            for xi in range(9):
                if xi in J or xi==a:
                    continue
                # Divide the integral by a^2 and substitute X=a*t.
                p=[one]
                for i in J+(xi,):
                    p=mulfac(p,nodes[a],neg(nodes[i]))
                result=zero
                for j,x in enumerate(p):
                    result=add(result,mul(x,hull(Fraction(1,j+2))))
                assert result[0]>0 or result[1]<0, (J,a,xi,result)
                count+=1
    counts.append(count)
assert counts==[343,882,1225,980]
print(counts,'verified',sum(counts))
