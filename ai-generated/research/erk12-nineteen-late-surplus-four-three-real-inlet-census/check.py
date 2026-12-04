"""Exact closed rational interval arithmetic. Use --boxes for labeled isolating boxes."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from sys import argv
from dataclasses import dataclass

@dataclass(frozen=True)
class I:
    lo: F
    hi: F
    def __post_init__(self):
        assert self.lo <= self.hi
    def __add__(self, other):
        o = box(other)
        return I(self.lo+o.lo,self.hi+o.hi)
    __radd__ = __add__
    def __neg__(self): return I(-self.hi,-self.lo)
    def __sub__(self, other): return self+(-box(other))
    def __rsub__(self, other): return box(other)+(-self)
    def __mul__(self, other):
        o=box(other)
        v=[self.lo*o.lo,self.lo*o.hi,self.hi*o.lo,self.hi*o.hi]
        return I(min(v),max(v))
    __rmul__ = __mul__
    def __truediv__(self, other):
        o=box(other)
        assert o.sign() in (-1,1)
        return self*I(1/o.hi,1/o.lo)
    def __rtruediv__(self, other): return box(other)/self
    def sign(self):
        if self.lo>0: return 1
        if self.hi<0: return -1
        if self.lo==self.hi==0: return 0
        return None
    def mid(self): return (self.lo+self.hi)/2
    def __pow__(self,n):
        assert isinstance(n,int) and n>=0
        return box(1) if n==0 else self*self**(n-1)

def box(x):
    return x if isinstance(x,I) else I(F(x),F(x))
def val(coefs,x):
    q=box(0)
    for a in coefs: q=q*x+a
    return q
def isolate(f, left, right, bits):
    left,right=F(left),F(right)
    l=f(box(left)).sign(); r=f(box(right)).sign()
    assert l in (-1,1) and r==-l
    while right-left > F(1,2**bits):
        for shift in (F(1,2),F(3,8),F(5,8)):
            m=left+(right-left)*shift
            s=f(box(m)).sign()
            if s is None: continue
            if s==0: return box(m)
            if s==l: left=m
            else: right=m
            break
        else: raise AssertionError("insufficient coefficient isolation")
    return I(left,right)
def sqrt_interval(v):
    assert v.sign()==1
    den=2**180
    def lf(x): return isqrt((x.numerator*den**2)//x.denominator)
    return I(F(lf(v.lo),den),F(lf(v.hi)+1,den))
def roots_quad(a,b,c):
    assert a.sign() in (-1,1)
    d=b*b-4*a*c
    if d.sign()==-1: return []
    assert d.sign()==1
    s=sqrt_interval(d)
    rs=sorted(((-b-s)/(2*a),(-b+s)/(2*a)),key=lambda y:y.lo)
    assert rs[0].hi<rs[1].lo
    return rs
def separate(xs):
    for a,b in combinations(xs,2):
        assert (box(a)-box(b)).sign() in (-1,1)

# D has one sign-changing real root in each disjoint displayed box,
# exhausting degree five (the midpoint is exactly 1/2).
d=lambda x:val((132,-330,300,-120,20,-1),x)
fixed=[isolate(d,F(l,100),F(r,100),190)
       for l,r in [(8,9),(26,27),(49,51),(73,74),(91,92)]]
assert fixed[2]==box(F(1,2))
counts=[]; fine=[]; regular_t=[]; exception_seen=set()
for ids in combinations(range(5),2):
    roots=[f for i,f in enumerate(fixed) if i not in ids]
    r0,r1,r2=roots
    p2=-sum(roots,box(0))
    p1=r0*r1+r0*r2+r1*r2; p0=-r0*r1*r2
    # x*pi'(x)+2*pi(x)
    critical=lambda s:val((5,4*p2,3*p1,2*p0),s)
    ends=[F(0)]+[s.mid() for s in roots]
    halves=[isolate(critical,l,r,130)/2 for l,r in zip(ends,ends[1:])]
    for i in ids: halves.append(fixed[i]/2)
    separate(halves)
    cells=[]; passed_ab=0
    for ti,t in enumerate(halves):
        # p(y)=pi(ty)=A y^3+B y^2+C y+D
        A=t**3; B=p2*t*t; C=p1*t; D=p0
        evaluate=lambda y:val((A,B,C,D),y)
        one=evaluate(box(1)); two=evaluate(box(2))
        assert one.sign() in (-1,1) and two.sign() in (-1,1)
        # H=(y-1)[(A+p(1))y^2+(A+B-p(1))y-D]
        h3=A+one
        ab=roots_quad(h3,A+B-one,-D)
        if not ab:
            cells.append(0); continue
        a,b=ab
        separate([0,1,2,a,b]); passed_ab+=1
        # 4p(y)-p(2)y(3y^2-15y+20)=(y-2)[j3 y^2+j2 y-2D].
        j3=4*A-3*two; j2=4*B+15*two+2*j3
        if ti<3:
            # Critical half clocks give an exact repeated 2.
            assert j3.sign() in (-1,1)
            zz=[-D/j3]
        else: zz=roots_quad(j3,j2,-2*D)
        if not zz:
            cells.append(0); continue
        if ti<3: regular_t.append(t)
        else: exception_seen.add(ids[ti-3])
        for z in zz:
            separate([0,1,2,a,b,z])
            assert evaluate(z).sign() in (-1,1)
            # Actual reciprocal, not the regular-double substitution at a failure.
            lam=1/(a-2)+1/(b-2)-2
            assert lam.sign() in (-1,1)
            # A stable, compact, rigorous dyadic output box.
            den=2**50
            def compact(s):
                lo=(s.lo*den).__floor__(); hi=(s.hi*den).__ceil__()
                assert hi-lo<=2
                return "["+str(lo)+","+str(hi)+"]"
            fine.append((str(ids[0]+1)+str(ids[1]+1),ti+1,
                         *[compact(x) for x in (t,t*a,t*b,t*z,-4*one,lam)]))
        cells.append(len(zz))
    counts.append((ids,passed_ab,cells))
separate(regular_t+[fixed[i]/2 for i in sorted(exception_seen)])
if "--boxes" in argv:
    print("pair\tt-index\tt\tA-small\tA-large\tfifth-clock\tT\tlambda")
    print("# All interval endpoints are integers divided by 2^50; both A orderings are allowed.")
    for z in fine: print(*z,sep="\t")
else:
    for (i,j),_,v in counts:
        print(str(i+1)+str(j+1),*v)
    print("half choices passing the first cubic:",sum(n for _,n,_ in counts))
    print("labeled half choices passing both:",sum(sum(y!=0 for y in v) for _,_,v in counts))
    print("distinct physical half clocks in those choices:",len(regular_t)+len(exception_seen))
    print("ordered inlets passing the fifth-clock test:",2*sum(sum(y!=0 for y in v) for _,_,v in counts))
    print("ordered tuples including the fifth score:",2*len(fine))
