"""Fixed-head constant-affine resonance exclusion and quadratic ingress identities."""
import sys
import sympy as s
mode=sys.argv[1]
assert mode in ("fast","direct")
t,d,q,r,a,b,k=s.symbols("t d q r a b k")
D=429*t**6-1287*t**5+1485*t**4-825*t**3+225*t**2-27*t+1
P,rem=s.div(D,t-r,t)
assert s.expand(rem-D.subs(t,r))==0
SL=b+6*(2-q)*t
L=a+t
B=(1+q)*L+(t-1)*s.diff(L,t)
G=k+4*(4-q)*s.diff(SL,t)*t
M=s.Poly(SL**2-L*G+SL*(t*s.diff(B,t)+2*B)-t*s.diff(SL,t)*B,t)
kv=s.solve(M.nth(1),k)[0]
assert M.nth(2)==0
assert s.expand(M.nth(0).subs(k,kv)
    -(b*b-2*b+a*(11*q-28)*b+30*a*a*(q-2)*(q-3)-6*a*(q-2)))==0
W2=(t-1)**3*(t-s.Rational(1,3))
assert s.expand(t*(t-1)*s.diff(W2,t,2)-2*s.diff(W2,t)-12*W2)==0
W=((8-q)*(7-q)*(6-q)*(5-q)*t**4-20*(7-q)*(6-q)*(5-q)*t**3
   +120*(6-q)*(5-q)*t**2-240*(5-q)*t+120)
H=s.Poly(t*W,t).integrate().as_expr()
F=s.Poly(t**2*((t-1)*s.diff(W,t)-(1+q)*W),t)
assert s.expand(6*(3-q)*H-F.as_expr())==0
assert s.expand(F.nth(2)-360*(3-q))==0
V=s.Poly((t-1)*W,t)
P0=s.Poly(P.subs(t,d*t),t)
A=P0.nth(0)/V.nth(0)
B=(P0.nth(1)-A*V.nth(1))/V.nth(0)
R={j:s.expand(14400*(P0.nth(j)-A*V.nth(j)-B*V.nth(j-1))) for j in range(2,6)}
E=[s.Poly(F.nth(2)*R[j]-F.nth(j)*R[2],d,q,r).primitive()[1].exquo(s.Poly(q-3,d,q,r)).as_expr()
   for j in range(3,6)]
assert [s.degree(e,d) for e in E]==[3,4,5]
def sylv(a,b,x):
    A,B=s.Poly(a,x).all_coeffs(),s.Poly(b,x).all_coeffs()
    m,n=len(A)-1,len(B)-1
    rows=[[0]*i+A+[0]*(n-1-i) for i in range(n)]
    rows += [[0]*i+B+[0]*(m-1-i) for i in range(m)]
    return s.Matrix(rows).det(method="domain-ge")
res=s.resultant if mode=="fast" else sylv
Rs=[]
for j,n in ((1,12),(2,15)):
    F=s.rem(res(E[0],E[j],d),D.subs(t,r),r)
    assert s.degree(F,q)==n
    Rs.append(s.Poly(F,q,r).exquo(s.Poly((q-3)*(q-5)**3,q,r)).as_expr())
assert [s.degree(f,q) for f in Rs]==[8,11]
def modpoly(f,x,p):
    return s.Poly.from_list([int(s.numer(c))*pow(int(s.denom(c)),-1,p)%p
                             for c in s.Poly(f,x).all_coeffs()],x,modulus=p)
for p in (1237,1361):
    dp=modpoly(D,t,p)
    roots=[a for a in range(p) if not dp.eval(a)]
    assert 429%p and s.isprime(p) and dp.degree()==6 and len(roots)==6
    for a in roots:
        fs=[modpoly(f.subs(r,a),q,p) for f in Rs]
        assert [f.degree() for f in fs]==[8,11]
        assert s.gcd(*fs).degree()==0
print("Exact resonant affine ingress and constant-fit exclusion verified.")
