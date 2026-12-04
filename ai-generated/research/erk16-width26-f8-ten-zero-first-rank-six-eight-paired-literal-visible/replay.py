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


import itertools
def sub(a,b): return add(a,neg(b))
def mulfac(p,c):
    out=[zero]*(len(p)+1)
    for i,b in enumerate(p):out[i]=sub(out[i],mul(c,b));out[i+1]=add(out[i+1],b)
    return out
def signed_integral(f,x):
    acc=zero
    for i,b in reversed(list(enumerate(f))):
        acc=add(mul(acc,x),mul(b,hull(Fraction(1,i+1))))
    return mul(acc,x)
def entry(roots,a,way,left_p,right_p,j):
    P=[one]
    for r in roots:P=mulfac(P,nodes[r])
    if way=='L':
        P=[zero]*(j+left_p) + P
        return signed_integral(P,nodes[a])
    P=neg_poly(mulfac([zero]*(j+right_p)+P,one))
    return sub(signed_integral(P,one),signed_integral(P,nodes[a]))
def neg_poly(p):return list(map(neg,p))
def det(M):
    acc=zero
    for perm in itertools.permutations(range(len(M))):
        s=(-1)**sum(u>v for j,u in enumerate(perm) for v in perm[j+1:])
        r=one
        for i,j in enumerate(perm):r=mul(r,M[i][j])
        acc=add(acc,r if s>0 else neg(r))
    return acc
def nz(a):return a[0]>0 or a[1]<0
proper=range(1,8)
for tag in ('1-off-origin','2-seed-origin','2-off-origin'):
    good=0;bad=[]
    if tag=='1-off-origin': rr=[(ell,) for ell in proper];nv=3
    elif tag=='2-seed-origin': rr=[(0,ell) for ell in proper];nv=3
    else: rr=list(itertools.combinations(proper,2));nv=3
    for roots in rr:
        for a,y in itertools.permutations([i for i in proper if i not in roots],2):
            if tag=='1-off-origin': rows=[(a,'L',1),(a,'L',2),(y,'R',0),(y,'R',1)]
            elif tag=='2-seed-origin': rows=[(a,'L',0),(a,'L',1),(y,'R',0)]
            else: rows=[(a,'L',1),(y,'R',0),(y,'R',1)]
            M=[[entry(roots,j,wey,r,r,i) for i in range(nv)] for j,wey,r in rows]
            if any(nz(det([M[i] for i in ids])) for ids in itertools.combinations(range(len(rows)),nv)):good+=1
            else:bad.append((roots,a,y))
    assert not bad, bad
    assert good==(420 if tag=='2-off-origin' else 210)
    print(tag,good,'verified')
