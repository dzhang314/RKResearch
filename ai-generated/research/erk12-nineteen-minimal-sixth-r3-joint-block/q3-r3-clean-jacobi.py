"""Exact arithmetic checks for the shared scored-clock pencil. SymPy + Fraction."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import comb, factorial, isqrt, prod
import sympy as s

X=s.Symbol('X')
J5=s.Poly(X**5-s.Rational(30,11)*X**4+s.Rational(30,11)*X**3-s.Rational(40,33)*X**2+s.Rational(5,22)*X-s.Rational(1,77),X)
J6=s.Poly(X**6-s.Rational(42,13)*X**5+s.Rational(105,26)*X**4-s.Rational(350,143)*X**3+s.Rational(105,143)*X**2-s.Rational(14,143)*X+s.Rational(7,1716),X)
for n,j in ((5,J5),(6,J6)):
    assert all(s.integrate(X**(k+1)*j.as_expr(),(X,0,1))==0 for k in range(n))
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
    certify_resultant_degree(e[0], e[1], a, t, ((3, 10), (3, 9)), 57)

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
    certify_resultant_degree(Q.subs(X,x), e, x, t, ((5, 5), (6, 12)), 90)

def certify_resultant_degree(f,g,x,t,bidegrees,bound):
    p,q=[s.Poly(h,x,t).clear_denoms()[1].primitive()[1] for h in (f,g)]
    (m,a),(n,b)=bidegrees
    assert p.degree(x)==m and p.degree(t)<=a
    assert q.degree(x)==n and q.degree(t)<=b
    assert n*a+m*b==bound
    u,v=[s.Poly(h.as_expr().subs(t,2),x,modulus=17) for h in (p,q)]
    assert u.degree()==m and v.degree()==n and u.resultant(v)%17
    print(f"Nonzero degree-at-most-{bound} resultant: specialization at 2 is {int(u.resultant(v))%17} mod 17.")

def clock_field_degree_check():
    from sympy.polys.agca.extensions import MonogenicFiniteExtension
    # The integral reflected pencil is 1716 J6 + 462 T J5 with T = 26 tau/7.
    f,g=[s.Poly(k*j.as_expr().subs(X,1-X),X,domain=s.ZZ)
         for k,j in ((1716,J6),(462,J5))]
    variables=s.symbols('t u w x')
    partials=[s.Poly(s.diff(core(*variables),v),*variables) for v in variables]
    for prime,tau,d,linears,a,b,role,slope in (
        (53,27,2,(12,17,18,52),34,35,(0,1,2,3),26),
        (79,6,3,(50,54,64,78),22,25,(4,5,2,3),2),
    ):
        assert prime not in (2,3,7,11,13) and s.isprime(prime)
        defining=s.Poly(X**2-d,X,modulus=prime)
        assert defining.is_irreducible
        field=MonogenicFiniteExtension(defining)
        e=field.generator
        roots=[field.convert(r) for r in linears]+[a+b*e,a-b*e]
        assert len(set(roots))==6
        def ev(poly,values):
            return sum((int(c)*prod(v**k for v,k in zip(values,ks))
                        for ks,c in poly.terms()),field.zero)
        pencil=f+tau*g
        assert all(ev(pencil,(r,))==field.zero for r in roots)
        speeds=[-ev(g,(r,))/ev(pencil.diff(),(r,)) for r in roots]
        zeros=[(i,j,k,l) for i,j in combinations(range(6),2)
               for k,l in permutations([v for v in range(6) if v not in (i,j)],2)
               if core(*(roots[v] for v in (i,j,k,l)))==field.zero]
        assert zeros==[role]
        vals=tuple(roots[v] for v in role)
        assert sum(ev(q,vals)*speeds[v] for q,v in zip(partials,role))==field.convert(slope)
        print(f"Simple clock norm root: tau={tau} mod {prime}, unique roles {role}, derivative {slope}.")

if __name__=='__main__':
    four_score_norm()
    leading_norm_check()
    fixed_unit_check()
    fourth_amplitude_check()
    later_clean_indicator_check()
    clock_field_degree_check()
