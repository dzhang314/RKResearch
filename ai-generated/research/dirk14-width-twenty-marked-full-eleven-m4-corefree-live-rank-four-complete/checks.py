"""Exact arithmetic for the rank-four quotient residual chronology."""
import sys
import sympy as s
mode=sys.argv[1]
assert mode in ("standard","direct")
x,a,z,r,u=s.symbols("x a z r u")
D=1-27*x+225*x*x-825*x**3+1485*x**4-1287*x**5+429*x**6

# The inserted residual's quartic coefficient recurrence and moment comparison.
V=x**4-20*x**3/(z+5)+120*x**2/((z+5)*(z+4))-240*x/((z+5)*(z+4)*(z+3))+120/((z+5)*(z+4)*(z+3)*(z+2))
F=((x-1)*s.diff(V,x)+(z-4)*V)/(6*z)
assert s.cancel(2*F+x*s.diff(F,x)-V)==0
assert s.cancel(V.subs(x,1)-z*(z-1)*(z-2)*(z-3)/((z+2)*(z+3)*(z+4)*(z+5)))==0
assert s.expand(x*V.subs(z,-1)-((x-1)**5+1))==0
assert s.expand(((1-r)*u+1-r*(z-2)).subs(u,2-z))==3-z
assert s.expand((1-r*(z-2))+r*(z-3))==1-r
print("inserted residual: quartic recurrence, exceptional guards and moment comparison")

# The full fixed proper-card integral guard (including same-root receiver).
def valmod(f,t,p):
    v=0
    for c in s.Poly(f,x).all_coeffs():
        n,d=c.as_numer_denom()
        v=(v*t+int(n)*pow(int(d),-1,p))%p
    return v
P=s.Poly(D,x)
for prime in (1237,1361):
    assert int(P.LC())%prime!=0
    roots=[i for i in range(prime) if valmod(D,i,prime)==0]
    assert len(roots)==6 and all(valmod(s.diff(D,x),i,prime) for i in roots)
    product=1
    for i in roots:
        if mode=="standard":
            q=s.Poly(D,x,modulus=prime).exquo(s.Poly(x-i,x,modulus=prime))
            coeff=[int(q.nth(j))%prime for j in range(6)]
        else:
            # Descending synthetic division.
            coeff=[0]*6; coeff[5]=429%prime
            for j in reversed(range(5)):
                coeff[j]=(int(P.nth(j+1))+i*coeff[j+1])%prime
            assert (int(P.nth(0))+i*coeff[0])%prime==0
        for j in roots:
            k=sum(c*pow(j,l+2,prime)*pow(l+2,-1,prime) for l,c in enumerate(coeff))%prime
            assert k
            product=product*k%prime
    print(f"proper-card guard: 36 ordered pairs at {prime}, product {product}")

def sylv(f,g):
    m,n=f.degree(),g.degree()
    rows=[[0]*i+f.all_coeffs()+[0]*(n-i-1) for i in range(n)]
    rows += [[0]*i+g.all_coeffs()+[0]*(m-i-1) for i in range(m)]
    return s.Matrix(rows).det(method="domain-ge")

# The quadratic-D case, using the genuine first-four Jacobi pencil,
# true fifth endpoint and true scalar head interpolant.
K=s.QQ.frac_field(a)
def p(v):return s.Poly(v,x,domain=K)
for sig in range(-7,-2):
    m=-sig-1
    def ortho(n):
        if mode=="standard":
            moment=lambda j:s.factorial(j+1)/s.rf(2-sig,j)
            G=s.Matrix(n,n,lambda i,j:moment(i+j))
            v=G.inv()*s.Matrix([-moment(n+j) for j in range(n)])
            return p(x**n+sum(v[j]*x**j for j in range(n)))
        raw=s.diff(x**(n+1)*(1-x)**(n+m),x,n)
        return p(s.cancel(raw/(x*(1-x)**m))).monic()
    A,B=ortho(3),ortho(4)
    U=B+A.mul_ground(a); V=U*p(x-1); f=p(x)*V
    R=(p(D)*A.invert(U)).rem(U)
    r1=s.cancel(R.eval(1)); L=s.Poly(s.fraction(r1)[0],a).monic()
    assert L.degree()==1
    W=p(x)*A+(p(x)*U).mul_ground(s.cancel((1/r1-A.eval(1))/U.eval(1)))
    assert W.eval(0)==0 and (R*W-p(x*D)).rem(V).is_zero
    if mode=="standard":
        inv=W.invert(V)
        qf,qw,qxw=[(g.integrate()*inv).rem(V) for g in (f,W,p(x)*W)]
    else:
        cols=[(W*p(x**i)).rem(V) for i in range(5)]
        M=s.Matrix(5,5,lambda i,j:cols[j].nth(i))
        def muldiv(g):
            B=g.integrate().rem(V)
            v=M.inv()*s.Matrix([B.nth(i) for i in range(5)])
            q=p(sum(v[i]*x**i for i in range(5)))
            assert (W*q-B).rem(V).is_zero
            return q
        qf,qw,qxw=[muldiv(g) for g in (f,W,p(x)*W)]
    qc=p(x)*qw-qxw
    assert R.degree()<=2 and qf.degree()<=2 and qc.degree()<=2
    result=lambda g:s.cancel(R.resultant(g) if mode=="standard" else sylv(R,g))
    n1=s.Poly(s.fraction(result(qf))[0],a); n2=s.Poly(s.fraction(result(qc))[0],a)
    gcd=s.gcd(n1,n2).monic()
    assert gcd.as_expr()==(L.as_expr() if sig<=-5 else 1)
    # No introduced denominator exception in these cleared resultant numerators.
    for g in (R,qf,qw,qxw,qc):
        for c in g.all_coeffs():
            den=s.Poly(s.fraction(s.cancel(c))[1],a)
            assert den.degree()==0 or den.rem(L).is_zero
            while den.degree()>0:
                den=den.exquo(L)
    print(f"sigma {sig}: quadratic residual gcd {'R(1)' if sig<=-5 else '1'}")

# Fixed affine-D branch. The same genuine f primitive must vanish
# at a zero-base residual root of R.
Us=[[4004,-5291,2244,-341,14],[3575,-4895,2145,-335,14],
    [1485,-2145,990,-162,7],[165,-255,126,-22,1],[240,-402,216,-41,2]]
Rs=[[46,-43],[162,-151],[77,-71],[26,-23],[9,-7]]
expect=[s.Rational(-16119,2420704),s.Rational(-121,6075),
        s.Rational(-248,29645),s.Rational(-4203,1301300),s.Rational(-3217,1965600)]
zero=[s.Rational(-127,3432),s.Rational(-428,10725),s.Rational(-32,4455),
      s.Rational(-17,17325),s.Rational(-17,327600)]
for i,(u,Rc) in enumerate(zip(Us,Rs)):
    V=s.Poly((x-1)*s.Poly.from_list(u,x).monic().as_expr(),x)
    R=s.Poly.from_list(Rc,x)
    f=s.Poly(x,x)*V
    B=(R*f.integrate()).rem(V)
    if mode=="standard":
        q=(B*s.Poly(D,x).invert(V)).rem(V)
    else:
        cols=[s.Poly(D*x**j,x).rem(V) for j in range(5)]
        M=s.Matrix(5,5,lambda i,j:cols[j].nth(i))
        v=M.inv()*s.Matrix([B.nth(j) for j in range(5)])
        q=s.Poly(sum(v[j]*x**j for j in range(5)),x)
        assert (s.Poly(D,x)*q-B).rem(V).is_zero
    rho=-R.nth(0)/R.nth(1)
    assert q.eval(rho)==expect[i]!=0 and q.eval(0)==zero[i]!=0
    print(f"sigma {i-7}: affine residual primitive nonzero at R-root and zero")
