"""Exact replay for minimal promotion of a fixed classical RK4 prefix."""
from fractions import Fraction as F
from functools import lru_cache
from math import prod

half = F(1,2)

def dot(u,v):
    return sum(a*b for a,b in zip(u,v,strict=True))

def mul_linear(p,c):
    out = [F(0)]*(len(p)+1)
    for i,a in enumerate(p):
        out[i] -= c*a
        out[i+1] += a
    return out

def quadrature(nodes):
    b=[]
    for a in nodes:
        p=[F(1)]
        for z in nodes:
            if z!=a:
                p=[u/(a-z) for u in mul_linear(p,z)]
        b.append(sum(u/(j+1) for j,u in enumerate(p)))
    return b

def P(x):
    return x*(x-half)*(x-1)

def child_reads(x):
    d=x*x/2
    return [x,d,d/2-P(x)/2,(x-half)*d+P(x)/2]

def decode_prefix(q):
    c,d,e,f=q
    # Invert the four literal columns 1,c,c^2,Ac of the classical prefix.
    a4=2*e-d
    a3=4*f-2*a4
    a2=4*(d-e)-a3
    a1=c-a2-a3-a4
    return [a1,a2,a3,a4]

def construct(x):
    x=F(x)
    y=half-F(1,20)/(x-half)
    assert x not in (0,half,1,y) and y not in (0,half,1)
    b1,b4,b5,b6=quadrature([F(0),F(1),x,y])
    b=[b1,F(0),F(0),b4,b5,b6]
    t=(x-y)*P(y)/P(x)
    r5=decode_prefix(child_reads(x))
    r6=decode_prefix([a-t*b for a,b in zip(child_reads(y),[1,x,x*x,x*x/2])])
    A=[[0]*6,[half,0,0,0,0,0],[0,half,0,0,0,0],[0,0,1,0,0,0],
       r5+[0,0],r6+[t,0]]
    assert [sum(r) for r in A] == [0,half,half,1,x,y]
    assert all(not any(r[i:]) for i,r in enumerate(A))
    return [[F(a) for a in r] for r in A], b

def graft_leaf(t):
    yield tuple(sorted(t+((),)))
    for i,u in enumerate(t):
        for v in graft_leaf(u):
            yield tuple(sorted(t[:i]+(v,)+t[i+1:]))

@lru_cache(None)
def tree_factor(t):
    n,k=1,1
    for u in t:
        j,v=tree_factor(u)
        n,k=n+j,k*v
    return n,n*k

def independent_residuals(A,b):
    @lru_cache(None)
    def phi(t):
        children=[phi(u) for u in t]
        return tuple(prod(dot(r,v) for v in children) for r in A)
    t_set={()}
    tall=()
    sizes=[]
    for i in range(1,7):
        sizes.append(len(t_set))
        if i<6:
            for t in t_set:
                assert dot(b,phi(t))==F(1,tree_factor(t)[1])
        else:
            assert dot(b,phi(tall))-F(1,720)==-F(1,288)
        tall=(tall,)
        t_set={u for t in t_set for u in graft_leaf(t)}
    assert sizes==[1,1,2,4,9,20]

A,b=construct(F(1,4))
assert A[4]==[F(9,64),F(0),F(5,32),F(-3,64),0,0]
assert A[5]==[F(63,625),F(567,2500),F(-77,625),F(231,2500),F(252,625),0]
assert b==[F(1,14),0,0,F(5,54),F(32,81),F(250,567)]
for x in (F(1,4),F(3,10),F(5,8),F(2,3),F(-1),F(2)):
    independent_residuals(*construct(x))

def residue(x,p):
    return x.numerator*pow(x.denominator,-1,p)%p

for p in (7,11,13,17,19):
    skip={0,1,pow(2,-1,p)}
    cases=[]
    for x in range(p):
        if x in skip:
            continue
        yp=residue(half-F(1,20)/(F(x)-half),p)
        if yp in skip or yp==x:
            continue
        A,b=construct(x)
        assert all(a.denominator%p for r in A for a in r)
        assert all(z.denominator%p for z in b)
        independent_residuals(A,b)
        cases.append((x,yp))
    assert bool(cases)==(p!=7)
    print("F_%d: %d regular directed pairs" % (p,len(cases)))
print("Six rational controls: all 17 rooted conditions pass; tall-six defect -1/288")
