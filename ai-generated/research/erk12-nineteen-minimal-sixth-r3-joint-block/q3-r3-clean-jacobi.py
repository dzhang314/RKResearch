"""Exact real exclusion of the quadratic and cubic clean-Jacobi fits. SymPy + Fraction."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import comb, factorial, isqrt, prod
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

def core(t,u,w,x):
    A=t+u; B=t*u
    c0=-4*A*B**2*w+14*B*(A**2-2*B)*w**2-10*A*B*w**3
    c1=2*A*B**2+(-15*A**2*B+48*B**2)*w+(3*A**3-18*A*B)*w**2+(-5*A**2+40*B)*w**3
    c2=2*A**2*B-12*B**2+(-2*A**3+18*A*B)*w+(4*A**2-32*B)*w**2
    return c0+c1*x+c2*x**2

def four_score_norm():
    t,u,w,x=s.symbols('t u w x'); nodes=[t,u,w]
    a=t+u+w; b=t*u+t*w+u*w; c=t*u*w
    F=lambda y:y**4/4-a*y**3/3+b*y**2/2-c*y
    G=lambda y:y**5/5-a*y**4/4+b*y**3/3-c*y**2/2
    R=lambda t,u,w:w*(w-u)*(t*(t-u)-(3*t-u)*(w-t))/(t*t*(t-u)**2)
    weights=[R(t,u,w),R(u,t,w),1]
    exact=sum(r*(G(x)*F(i)-F(x)*G(i))*s.prod((x-j)/(i-j) for j in nodes if i!=j) for i,r in zip(nodes,weights))
    reduced=w*x*(x-t)*(x-u)*(x-w)*core(t,u,w,x)/(120*(t-u)**2)
    assert s.cancel(exact-reduced)==0
    p=s.Poly(core(t,u,w,x),t,u,w,x)
    assert p.total_degree()==6 and [p.degree(y) for y in (t,u,w,x)]==[3,3,3,2]
    assert s.expand(core(t,u,w,x)-core(u,t,w,x))==0
    print('Exact reduced six-degree polynomial identity verified.')
    prime=40849
    assert all(prime % j for j in range(2,isqrt(prime)+1))
    roots=[10540,20031,30959,32165,32431,40415]
    cert=s.Poly(J6.as_expr().subs(X,1-X),X)
    assert len(set(roots))==6 and all(t not in (0,1) for t in roots)
    assert all(sum(int(a.p)*pow(int(a.q),-1,prime)*pow(t,k,prime)
                   for (k,),a in cert.terms())%prime==0 for t in roots)
    value=norm_product(roots,lambda *v:core(*v)%prime,prime)
    assert value==25755
    print(f"180 reduced factors nonzero at tau=0 mod {prime}; product={value}.")

def norm_product(labels,evaluate,prime):
    factors=[evaluate(t,u,w,x) for t,u in combinations(labels,2)
             for w,x in permutations([i for i in labels if i not in (t,u)],2)]
    assert len(factors)==180 and all(factors)
    return prod(factors)%prime

def leading_norm_check():
    # Five bounded roots tend to reflected J5. None marks the escaping root.
    prime=2267
    assert all(prime%j for j in range(2,isqrt(prime)+1))
    limit=[849,968,1034,1478,1856]
    cert=s.Poly(J5.as_expr().subs(X,1-X),X)
    assert len(set(limit))==5 and all(t not in (0,1) for t in limit)
    assert all(sum(int(a.p)*pow(int(a.q),-1,prime)*pow(t,k,prime)
                   for (k,),a in cert.terms())%prime==0 for t in limit)
    def top(*v):
        if None not in v:
            return core(*v)%prime
        i=v.index(None)
        degree=(3,3,3,2)[i]
        # For a degree-d polynomial, the d-th forward difference is d! times its leader.
        difference=sum((-1)**(degree-j)*comb(degree,j)*core(*(v[:i]+(j,)+v[i+1:]))
                       for j in range(degree+1))
        return difference*pow(factorial(degree),-1,prime)%prime
    value=norm_product(limit+[None],top,prime)
    assert value==1972
    print(f"Leading coefficient of the degree-330 norm mod {prime}: {value}.")

def origin_pool_check():
    # With zero origin pool, the six scored nodes are shifted Legendre.
    hull=J6+s.Rational(3,13)*J5
    assert all(s.integrate(X**j*hull.as_expr(),(X,0,1))==0 for j in range(6))
    prime=479
    assert all(prime%j for j in range(2,isqrt(prime)+1))
    roots=[83,157,195,285,323,397]
    cert=s.Poly(hull.as_expr().subs(X,1-X),X)
    assert len(set(roots))==6 and all(t not in (0,1) for t in roots)
    assert all(sum(int(a.p)*pow(int(a.q),-1,prime)*pow(t,k,prime)
                   for (k,),a in cert.terms())%prime==0 for t in roots)
    value=norm_product(roots,lambda *v:core(*v)%prime,prime)
    assert value==24
    print(f"Zero origin pool: shifted-Legendre norm nonzero mod {prime}; product={value}.")

def fixed_unit_check():
    prime=787
    assert all(prime%j for j in range(2,isqrt(prime)+1))
    roots=[21,253,394,535,767]
    d5=[-1,20,-120,300,-330,132]
    assert all(sum(a*(Q(1,k+j+2)-Q(1,k+j+3))
                   for k,a in enumerate(d5))==0 for j in range(5))
    assert len(set(roots))==5 and all(i not in (0,1) for i in roots)
    assert all(sum(a*pow(1-t,k,prime) for k,a in enumerate(d5))%prime==0 for t in roots)
    labels=roots+[1]
    def div(a,b):
        return a*pow(b%prime,-1,prime)%prime
    product=res_product=1
    count=resultants=0
    for t,u in combinations(labels,2):
        for w in labels:
            if w in (t,u):
                continue
            others=[x for x in labels if x not in (t,u,w)]
            aa,bb,cc=t+u+w,t*u+t*w+u*w,t*u*w
            def F(y):
                return (div(y**4,4)-div(aa*y**3,3)+div(bb*y*y,2)-cc*y)%prime
            def G(y):
                return (div(y**5,5)-div(aa*y**4,4)+div(bb*y**3,3)-div(cc*y*y,2))%prime
            def a_i(t,u,w):
                return div(w*(w-u)*(t*(t-u)-(3*t-u)*(w-t)),t*t*(t-u)**2)
            p,q=[0,0,0],[0,0,0]
            for i,a in zip((t,u,w),(a_i(t,u,w),a_i(u,t,w),1)):
                j,k=[z for z in (t,u,w) if z!=i]
                pf=div(-a*F(i),(i-j)*(i-k))
                qf=div(-a*G(i),(i-j)*(i-k))
                for n,h in enumerate((j*k,-j-k,1)):
                    p[n]=(p[n]+pf*h)%prime
                    q[n]=(q[n]+qf*h)%prime
            assert p[2]==0 and p[1]
            res=(p[1]**2*q[0]-p[0]*p[1]*q[1]+p[0]**2*q[2])%prime
            assert res
            res_product=res_product*res%prime
            resultants+=1
            for x in others:
                value=core(t,u,w,x)%prime
                assert value
                product=product*value%prime
                count+=1
    assert count==180 and resultants==60
    assert product==671 and res_product*res_product%prime==361
    print(f"Fixed unit pencil: {count} reduced factors and {resultants} coprime tests nonzero mod {prime}.")

def fourth_amplitude_check():
    a,y,t=s.symbols("a y t")
    j5,j6=[s.Poly(j.as_expr().subs(X,1-y),y) for j in (J5,J6)]
    assert s.gcd(j5,j6).degree()==0
    pencil=j6.as_expr()*j5.eval(t)-j5.as_expr()*j6.eval(t)
    other=s.Poly(pencil,y).exquo(s.Poly(y-t,y))
    hull=y**3-a*y**2+(a*t-s.Rational(9,10)*t**2)*y-a*t**2/6+t**3/5
    r=s.Poly(s.rem(other.as_expr(),hull,y),y)
    e=[s.cancel(r.nth(i)).as_numer_denom()[0] for i in range(3)]
    r01,r02=[s.resultant(e[0],e[i],a) for i in (1,2)]
    assert r01!=0 and r02!=0
    assert s.Poly(s.gcd(r01,r02),t).monic()==s.Poly(j5.eval(t)**3,t).monic()
    print("Zero fourth reverse amplitude excluded for the scored pencil.")

def later_clean_indicator_check():
    x,t=s.symbols("x t")
    j5,j6=J5.as_expr(),J6.as_expr()
    chi=X*j5
    divider=j6*j5.subs(X,t)-j5*j6.subs(X,t)
    Q=s.Poly(divider,X).exquo(s.Poly(X-t,X)).as_expr()
    J=s.integrate(X*Q,X)
    assert J.subs(X,0)==0
    cross=chi.subs(X,t)*J.subs(X,x)-chi.subs(X,x)*J.subs(X,t)
    e,den=s.cancel(cross/x).as_numer_denom()
    assert not den.free_symbols
    result=s.resultant(Q.subs(X,x),e,x)
    factors=s.factor_list(result)[1]
    assert sorted((s.degree(f,t),e) for f,e in factors)==[(1,5),(1,5),(5,5),(10,1),(40,1)]
    polys={(s.degree(f,t),e):s.Poly(f,t) for f,e in factors if s.degree(f,t)>1}
    assert polys[5,5].monic()==s.Poly(j5.subs(X,t),t).monic()
    assert result.subs(t,0)==result.subs(t,1)==0
    assert polys[10,1].count_roots(-s.oo,s.oo)==0
    R40=polys[40,1]
    possible=set(range(41))
    for prime,shape in [(19,[9,12,19]),(23,[1,5,34])]:
        f=s.Poly(R40.as_expr(),t,modulus=prime)
        pieces=f.factor_list()[1]
        assert f.degree()==40 and all(e==1 for _,e in pieces)
        assert sorted(g.degree() for g,_ in pieces)==shape
        sums={0}
        for degree in shape:
            sums|={u+degree for u in sums}
        possible&=sums
    assert possible=={0,40}

    prime,lam=593,330
    assert int(R40.LC())%prime and int(R40.eval(lam))%prime==0
    assert int(R40.diff().eval(lam))%prime
    def ev(f,a):
        n,d=s.fraction(f.subs(X,a))
        return int(n)*pow(int(d)%prime,-1,prime)%prime
    tau=-ev(j6,lam)*pow(ev(j5,lam),-1,prime)%prime
    clean=[49,54,294,330,406,488]
    assert tau==70 and len(set(clean))==6 and all(a not in (0,1) for a in clean)
    assert all((ev(j6,a)+tau*ev(j5,a))%prime==0 for a in clean)
    value=norm_product([(1-a)%prime for a in clean],lambda *v:core(*v)%prime,prime)
    assert value==495
    print(f"Later clean indicator excluded: degree-40 factor has norm {value} at its good place mod {prime}.")

if __name__=='__main__':
    quadratic()
    cubic()
    four_score_norm()
    leading_norm_check()
    origin_pool_check()
    fixed_unit_check()
    fourth_amplitude_check()
    later_clean_indicator_check()
