"""Exact scalar identities and independent fixed-head moment elimination."""
from math import factorial
import sys
import sympy as s
mode=sys.argv[1]
assert mode in ("fast","direct")
x,q,d,r=s.symbols("x q d r")
rf=s.rf
D=1-27*x+225*x**2-825*x**3+1485*x**4-1287*x**5+429*x**6
p=s.Poly(D,x)
cs=[rf(-6,j)*rf(9,j)/(rf(2,j)*factorial(j)) for j in range(7)]
assert all(cs[j]==p.nth(j) for j in range(7))
nu=[rf(2,j)/rf(1-q,j) for j in range(8)]
mu=[rf(2,j)/rf(2-q,j) for j in range(7)]
assert all(s.cancel((nu[j+1]-nu[j])-(1+q)*mu[j]/(1-q))==0 for j in range(7))
Q=s.Poly(sum(rf(-6,j)*rf(9,j)*x**j/(rf(2-q,j)*factorial(j)) for j in range(7)),x)
assert all(s.cancel((1-q)*cs[j]*nu[j]-(j+1-q)*Q.nth(j))==0 for j in range(7))
assert all(s.cancel((1-q)*cs[j]*nu[j+1]-(j+2)*Q.nth(j))==0 for j in range(7))
f=s.Poly(x*(1-x)*Q.diff().diff().as_expr()+(2-q-4*x)*Q.diff().as_expr()+54*Q.as_expr(),x)
assert all(s.cancel(c)==0 for c in f.all_coeffs())
assert s.cancel(Q.eval(1)-rf(-7-q,6)/rf(2-q,6))==0
assert s.cancel(Q.diff().eval(1)+54*rf(-7-q,5)/((2-q)*rf(3-q,5)))==0
J=lambda f:s.Poly(f,x).integrate().eval(1)
assert all(J(x**(i+1)*(1-x)*D)==0 for i in range(6))
for k in range(5):
    m=[J(x**(j+1)*(1-x)**(k+1)) for j in range(8)]
    assert all(s.cancel(nu[j].subs(q,-k-3)-m[j]/m[0])==0 for j in range(8))

if mode=="direct":
    P=s.Poly(s.div(D,x-r,x)[0],x)
    fs=[]
    for k in range(3):
        f=sum(P.nth(j)*factorial(j+k+1)*d**j *
          s.prod(m-q for m in range(j+k+1,k+6)) for j in range(6))
        fs.append(s.Poly(f,d,q,r).primitive()[1].as_expr())
    assert [s.Poly(f,d,q,r).degree_list() for f in fs]==[(5,5,5)]*3
    Ys=[]
    for j,factors,degree in [(1,{-1:5,2:1,3:2,4:3,5:4},10),
                             (2,{-1:5,3:1,4:2,5:3},14)]:
        R=s.rem(s.resultant(fs[0],fs[j],d),D.subs(x,r),r)
        assert s.degree(R,q)==25
        R=s.Poly(R,q,r).exquo(s.Poly(s.prod((q-a)**n for a,n in factors.items()),q,r)).as_expr()
        assert s.degree(R,q)==degree
        Ys.append(R)
    def modpoly(f,x,p):
        return s.Poly.from_list([int(s.numer(c))*pow(int(s.denom(c)),-1,p)%p
                                 for c in s.Poly(f,x).all_coeffs()],x,modulus=p)
    for p in (1237,1361):
        assert s.isprime(p) and 429 % p
        dp=modpoly(D,x,p)
        roots=[a for a in range(p) if not dp.eval(a)]
        assert dp.degree()==len(roots)==6
        for a in roots:
            fields=[modpoly(v.subs(r,a),q,p) for v in Ys]
            assert [f.degree() for f in fields]==[10,14]
            assert s.gcd(*fields).degree()==0
print("Exact two-moment differential obstruction and all fixed positive moment identities verified.")
