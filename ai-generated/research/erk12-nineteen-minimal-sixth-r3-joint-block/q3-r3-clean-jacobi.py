"""Exact interval depletion for the r=3, Bh-in-K quadratic clean branch."""
from fractions import Fraction as Q
from itertools import permutations
import sympy as s

class I:
    def __init__(self, a, b=None): self.a,self.b=Q(a),Q(a if b is None else b)
    def __add__(self,o):
        o=conv(o); return I(self.a+o.a,self.b+o.b)
    __radd__=__add__
    def __neg__(self): return I(-self.b,-self.a)
    def __sub__(self,o): return self+-conv(o)
    def __rsub__(self,o): return conv(o)+-self
    def __mul__(self,o):
        o=conv(o); a=[self.a*o.a,self.a*o.b,self.b*o.a,self.b*o.b]; return I(min(a),max(a))
    __rmul__=__mul__
    def __truediv__(self,o):
        o=conv(o); assert o.sign(); return self*I(1/o.b,1/o.a)
    def __rtruediv__(self,o): return conv(o)/self
    def __pow__(self,n):
        r=I(1)
        for _ in range(n): r=r*self
        return r
    def sign(self): return 1 if self.a>0 else -1 if self.b<0 else 0

def conv(o): return o if isinstance(o,I) else I(o)
def subs(f,z):
    r=I(0)
    for a in s.Poly(f,X).all_coeffs(): r=r*z+Q(int(a.p),int(a.q))
    return r
def fq(x): return Q(int(x.p),int(x.q))
X=s.symbols('X')
J5=X**5-s.Rational(30,11)*X**4+s.Rational(30,11)*X**3-s.Rational(40,33)*X**2+s.Rational(5,22)*X-s.Rational(1,77)
J6=X**6-s.Rational(42,13)*X**5+s.Rational(105,26)*X**4-s.Rational(350,143)*X**3+s.Rational(105,143)*X**2-s.Rational(14,143)*X+s.Rational(7,1716)
for n,J in [(5,J5),(6,J6)]:
    assert all(s.integrate(X**(j+1)*J,(X,0,1))==0 for j in range(n))
G=s.Poly(s.cancel((J6*J5.subs(X,3*X/4)-J5*J6.subs(X,3*X/4))/X),X)
boxes=G.intervals(eps=s.Rational(1,10**27))
assert len(boxes)==2 and [m for _,m in boxes]==[1,1]
# Each pair brackets one of the OTHER four roots of J6+tau J5.
other=[[(452690,452692),(1808925,1808928),(3895188,3895191),(9667235,9667238)],
       [(906481,906485),(2832832,2832837),(5320215,5320219),(7768751,7768755)]]
counts=[]
for (((a,b),_), raw) in zip(boxes,other):
    x=I(fq(a),fq(b)); y=3*x/4
    assert x.sign()==y.sign()==1 and subs(J5,x).sign() and subs(J5,y).sign()
    tau=-subs(J6,x)/subs(J5,x)
    cand=[I(Q(a,10**7),Q(b,10**7)) for a,b in raw]
    for j,r in enumerate([x,y]+cand):
        assert r.sign() and (1-r).sign()
        assert all((r-q).sign() for q in ([x,y]+cand)[:j])
    for r in cand:
        assert (subs(J6,I(r.a))+tau*subs(J5,I(r.a))).sign()*(subs(J6,I(r.b))+tau*subs(J5,I(r.b))).sign()==-1
    def P(q): return q*q-Q(6,5)*x*q+Q(3,10)*x*x
    assert all(P(r).sign() and subs(J5,r).sign() for r in [x,y]+cand)
    def R(q): return P(q)/subs(J5,q)
    def A(t,u,w):
        return w*(w-u)**2/(t*(t-u)**2)*(1-(1/t+2/(t-u))*(w-t))
    c=0
    for f,g,h in permutations(cand,3):
        t,u,w=1-f,1-g,1-h
        e1=R(h)*A(t,u,w)-R(f)*(w-u)/(t-u)
        e2=R(h)*A(u,t,w)-R(g)*(w-t)/(u-t)
        assert e1.sign() or e2.sign(), (f.a,g.a,h.a)
        c+=1
    counts.append(c)
assert counts==[24,24]
print('Two exact real x-isolators; four other Jacobi roots per branch; 48 ordered reverse triples excluded by interval signs.')
