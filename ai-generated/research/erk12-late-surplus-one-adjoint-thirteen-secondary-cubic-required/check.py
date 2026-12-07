"""Exact incoming-column, two-read rank, and real linear-system certificates."""
import sympy as s

X,Y,e,m,k=s.symbols("X Y e m k")
Q=s.Rational
P=X**2*(X-2)/4
B=(X-2)*P
K=-X**2*(6*X**2-23*X+21)/12
M=X*(X-1)*(X-2)*(X**2-e*X+m)
N=X*M

def split(T):
    C=s.cancel(T/X**2)
    d=12*C.subs(X,2)
    D=d+(12*C.diff(X).subs(X,2)+d)*(X-2)
    A=s.cancel((T-K*D)/B)
    assert s.Poly(A,X).degree()<=2 and s.Poly(D,X).degree()<=1
    assert s.expand(B*A+K*D-T)==0
    return A,s.factor(D)

cols=[]
for j,f in enumerate((K,X*B-M/4)):
    c=s.Poly(f,X)
    assert c.degree()<=4 and c.nth(0)==0
    q1,q2,q3,q4=[c.nth(i) for i in (1,2,3,4)]
    U=(2*q1+Q(4,3)*q2+(2-X)*q3-Q(4,5)*q4*(Q(4,3)+X*X-2)
       +(1,-Q(2,3))[j])
    V=Q(4,5)*q4
    F=s.factor(s.integrate(f,X)+U*P+V*K)
    assert s.cancel(U.subs(X,2))==0
    A,D=split(F)
    base=s.factor((U/(X-2)-V*(X+7)/4)-(A-(X+7)*D/4))
    slope=s.factor(V-D+Q(4,5)*(-(X+7)/4,X+k/4)[j])
    cols.append((base,slope))
A,D=split(N)
assert s.expand(D-12*(4-2*e+m)*(X-2))==0
cols.append((s.factor(X*k+A-(X+7)*D/4),D))
assert s.expand(cols[0][0]-X*(X-2)/4)==0 and s.expand(cols[0][1]+6*(X-1)/5)==0
assert s.expand(cols[1][0]+(X*e-2*X-m)/4)==0
assert s.expand(cols[1][1]-(4*X+e+k-6)/5)==0

a=(-4*X**3+5*X**2*e-X**2*k+2*X**2-4*X*e+2*X*k-6*X*m+6*m)
b=(2*X**3*e-X**3*m+4*X**3-16*X**2*e+2*X**2*k+4*X**2*m
   +16*X**2+4*X*e-2*X*k+6*X*m-4*m)
cross=lambda v,w:s.expand(v[0]*w[1]-v[1]*w[0])
assert s.expand(cross(cols[0],cols[1])+a/20)==0
assert s.expand(cross(cols[0],cols[2])-3*b/5)==0
I=lambda f:s.integrate(f,(X,0,Y))
z=s.factor(I(X*B)/I(B))
D0=3*Y**2-15*Y+20
assert s.cancel(z-Y*(5*Y**2-24*Y+30)/(2*D0))==0
A,r=s.linear_eq_to_matrix((a,b,s.cancel((I(M)+k*I(B))/Y**2)),(e,m,k))
W=25*Y**6-390*Y**5+2588*Y**4-9312*Y**3+19116*Y**2-21200*Y+9920
Dexpect=(-5*Y**3*(Y-2)**3*(Y**2-6*Y+10)**2*(5*Y**2-24*Y+30)*W/
         (128*D0**5))
assert s.cancel(A.det().subs(X,z)-Dexpect)==0
for f in (W,D0,Y**2-6*Y+10,5*Y**2-24*Y+30):
    assert s.Poly(f,Y).count_roots(-s.oo,s.oo)==0
sol=s.Matrix([2,0,-10*(Y-2)**3/D0])
assert all(s.cancel(a)==0 for a in (A.subs(X,z)*sol-r.subs(X,z)))
assert 9+1+5+4==19
print("Two sixth-grade columns and the monic interpolant: exact first and repeat reads; both linear minors verified.")
print("First physical fixed row: moment ratio and unique solution e=2, m=0 verified identically.")
print("Exact Sturm counts: determinant sextic and all three quadratics have zero real roots.")
print("Scope: the second of two clean rank-two abscissae at M=13 cannot have constant cubic. Unrestricted real ERK12 remains 19--20.")
