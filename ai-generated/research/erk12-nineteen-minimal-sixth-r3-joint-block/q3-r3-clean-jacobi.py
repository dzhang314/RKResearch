"""Exact real exclusion of the quadratic and cubic clean-Jacobi fits. SymPy + Fraction."""
from fractions import Fraction as Q
from itertools import permutations
from math import isqrt, prod
import sympy as s

GRID=10**360
def floor(x): return x.numerator//x.denominator
def ceil(x): return -floor(-x)
class I:
    def __init__(self,a,b=None):
        a,b=Q(a),Q(a if b is None else b)
        assert a<=b
        self.a,self.b=Q(floor(a*GRID),GRID),Q(ceil(b*GRID),GRID)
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
        assert n>=0
        r=I(1)
        for _ in range(n): r=r*self
        return r
    def sign(self): return 1 if self.a>0 else -1 if self.b<0 else 0
    def around(self): return float((self.a+self.b)/2)
    def overlaps(self,o): return self.a<=o.b and o.a<=self.b

def conv(o): return o if isinstance(o,I) else I(o)
def fq(x): return Q(int(x.p),int(x.q))
def subs(f,v):
    r=I(0)
    for a in f.all_coeffs(): r=r*v+fq(a)
    return r
X,Z=s.symbols('X Z')
J5=s.Poly(X**5-s.Rational(30,11)*X**4+s.Rational(30,11)*X**3-s.Rational(40,33)*X**2+s.Rational(5,22)*X-s.Rational(1,77),X)
J6=s.Poly(X**6-s.Rational(42,13)*X**5+s.Rational(105,26)*X**4-s.Rational(350,143)*X**3+s.Rational(105,143)*X**2-s.Rational(14,143)*X+s.Rational(7,1716),X)
for n,j in ((5,J5),(6,J6)):
    assert all(s.integrate(X**(k+1)*j.as_expr(),(X,0,1))==0 for k in range(n))
def hermite(t,u,w):
    return w*(w-u)**2/(t*(t-u)**2)*(1-(1/t+2/(t-u))*(w-t))

def exclude_reverse_triples(candidates, ratio, *, affine=False):
    count=0
    for f,g,h in permutations(candidates,3):
        t,u,w=1-f,1-g,1-h
        c1=ratio(f)*(w-u)/(t-u)
        c2=ratio(g)*(w-t)/(u-t)
        d1=ratio(h)*hermite(t,u,w)
        d2=ratio(h)*hermite(u,t,w)
        if affine:
            # Clear the unknown divisor X-lambda in both equations.
            # c1*(h-lambda)=d1*(f-lambda); c2*(h-lambda)=d2*(g-lambda).
            determinant=d1*c2*(h-f)+c1*d2*(g-h)+d1*d2*(f-g)
            excluded=determinant.sign()
        else:
            excluded=(d1-c1).sign() or (d2-c2).sign()
        assert excluded, (f.around(),g.around(),h.around())
        count+=1
    assert count==24
    return count


def quadratic():
    G=s.Poly(s.cancel((J6.as_expr()*J5.as_expr().subs(X,3*X/4)-J5.as_expr()*J6.as_expr().subs(X,3*X/4))/X),X)
    boxes=G.intervals(eps=s.Rational(1,10**27))
    assert len(boxes)==2 and [m for _,m in boxes]==[1,1]
    # Each pair brackets one of the OTHER four roots of J6+tau J5.
    other=[[(452690,452692),(1808925,1808928),(3895188,3895191),(9667235,9667238)],
           [(906481,906485),(2832832,2832837),(5320215,5320219),(7768751,7768755)]]
    counts=[]
    affine_counts=[]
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
        counts.append(exclude_reverse_triples(cand,R))
        affine_counts.append(exclude_reverse_triples(cand,R,affine=True))
    assert counts==affine_counts==[24,24]
    print('Two exact real x-isolators; four other Jacobi roots per branch; 48 ordered reverse triples excluded, for both constant and affine clean divisors.')

def cubic():
    D=(5*Z-2)*(7*Z-6); N=100*Z**4-460*Z**3+819*Z**2-672*Z+210
    alpha=-2*(5*Z**2+4*Z-6)/(3*(4*Z-3))
    fit=X**3+alpha*X**2-s.Rational(6,5)*(alpha+1)*X+s.Rational(3,10)*alpha+s.Rational(2,5)
    J=lambda expr,end:s.integrate(expr,(X,0,end))
    assert s.cancel(J(X*fit,1))==s.cancel(J(X**2*fit,1))==0
    assert s.cancel(J(X*(X-1)*fit,Z))==0
    assert s.cancel(J(X**3*fit,1)+D/(6300*(4*Z-3)))==0
    assert s.cancel(J(X**2*(X-1)*fit,Z)-Z**4*N/(6300*(4*Z-3)))==0
    PencilTests=[s.Poly(s.cancel((D*j.as_expr().subs(X,X*Z)+Z**3*N*j.as_expr())/(Z-1)),X,Z).clear_denoms()[1].primitive()[1].as_expr() for j in (J5,J6)]
    sub=s.subresultants(*PencilTests,X)
    assert [s.degree(f,X) for f in sub]==[6,5,4,3,2,1,0]
    res=s.Poly(sub[-1],Z).primitive()[1]
    fac=s.factor_list(res)[1]
    assert [(f.degree(),k) for f,k in fac]==[(1,15),(6,1),(50,1)] and fac[0][0].monic().as_expr()==Z
    f6,f50=fac[1][0],fac[2][0]
    A,B=[s.Poly(q,Z) for q in s.Poly(sub[-2],X).all_coeffs()]
    assert s.gcd(A,f6).degree()==0 and (B%f6).is_zero
    assert s.gcd(A,f50).degree()==s.gcd(B,f50).degree()==0
    A,B=A%f50,B%f50
    boxes=f50.intervals(eps=s.Rational(1,10**240))
    assert len(boxes)==12 and all(k==1 for _,k in boxes)

    allcount=0
    for j,((a,b),_) in enumerate(boxes):
        z=I(fq(a),fq(b))
        assert all((z-v).sign() for v in (0,1,Q(3,4),Q(2,5),Q(6,7)))
        x=-subs(B,z)/subs(A,z); y=x*z
        assert x.sign() and y.sign() and not x.overlaps(y)
        assert subs(J5,x).sign() and subs(J5,y).sign()
        tau=-subs(J6,x)/subs(J5,x)
        mid=Q(round((tau.a+tau.b)/2*10**30),10**30)
        midpoly=J6+s.Rational(mid.numerator,mid.denominator)*J5
        near=midpoly.intervals(eps=s.Rational(1,10**20))
        assert len(near)==6 and all(k==1 for _,k in near)
        margin=Q(1,10**15)
        roots=[I(fq(c)-margin,fq(d)+margin) for ((c,d),_) in near]
        exact=[x,y]; cand=[]
        for r in roots:
            assert (subs(J6,I(r.a))+tau*subs(J5,I(r.a))).sign()*(subs(J6,I(r.b))+tau*subs(J5,I(r.b))).sign()==-1
            if not r.overlaps(x) and not r.overlaps(y): cand.append(r)
        assert sum(r.overlaps(x) for r in roots)==sum(r.overlaps(y) for r in roots)==1 and len(cand)==4
        exact+=cand
        for i,r in enumerate(exact):
            assert r.sign() and (1-r).sign() and subs(J5,r).sign()
            assert all(not r.overlaps(q) for q in exact[:i])
        alpha=-2*(5*z**2+4*z-6)/(3*(4*z-3))
        def p(c):
            q=c/x
            return q**3+alpha*q**2-Q(6,5)*(alpha+1)*q+Q(3,10)*alpha+Q(2,5)
        assert all(p(q).sign() for q in exact)
        ratio=lambda c:p(c)/subs(J5,c)
        count=exclude_reverse_triples(cand,ratio)
        print(j+1,'z,x,y:',*[f'{q.around():.9f}' for q in (z,x,y)],
              'reverse triples excluded',count,flush=True)
        allcount+=count
    assert allcount==288
    print('Resultant: zero-clock factors rejected, all 12 real cubic candidates and all 288 ordered reverse triples excluded exactly.')

def four_score_norm():
    """Show the reflected clean-pencil norm is nonzero at tau=0."""
    prime=40849
    assert all(prime % j for j in range(2,isqrt(prime)+1))
    roots=[10540,20031,30959,32165,32431,40415]
    cert=J6.as_expr().subs(X,1-X)
    assert len(set(roots))==6 and all(t not in (0,1) for t in roots)
    def div(a,b):
        return int(a)*pow(int(b)%prime,-1,prime)%prime
    assert all(sum(div(a.p,a.q)*pow(t,k,prime)
                   for (k,),a in s.Poly(cert,X).terms())%prime==0
               for t in roots)

    def ratio(t,u,w):
        return div(w*(w-u)*(t*(t-u)-(3*t-u)*(w-t)),t*t*(t-u)**2)

    def factor(t,u,w,x):
        a,b,c=t+u+w,t*u+t*w+u*w,t*u*w
        def F(y):
            return (div(y**4,4)-div(a*y**3,3)+div(b*y*y,2)-c*y)%prime
        def G(y):
            return (div(y**5,5)-div(a*y**4,4)+div(b*y**3,3)-div(c*y*y,2))%prime
        labels=(t,u,w)
        amps=(ratio(t,u,w),ratio(u,t,w),1)
        denominators=[prod(i-j for j in labels if j!=i) for i in labels]
        assert sum(div(-k*F(i),d) for i,k,d in zip(labels,amps,denominators))%prime==0
        kernels=[div(prod(x-j for j in labels if j!=i),d)
                 for i,d in zip(labels,denominators)]
        p=sum(-k*F(i)*l for i,k,l in zip(labels,amps,kernels))%prime
        q=sum(-k*G(i)*l for i,k,l in zip(labels,amps,kernels))%prime
        clear=t*t*u*u*(t-u)**3*(t-w)*(u-w)
        return clear*(F(x)*q-G(x)*p)%prime

    # Include the reflected origin, without requiring it to score last.
    factors=[factor(*q) for q in permutations(roots+[1],4)]
    assert len(factors)==840 and all(factors)
    norm=prod(factors)%prime
    assert norm==18196
    print(f"840 ordered four-score factors nonzero at tau=0 mod {prime}; cleared norm={norm}")

if __name__=='__main__':
    quadratic()
    cubic()
    four_score_norm()
