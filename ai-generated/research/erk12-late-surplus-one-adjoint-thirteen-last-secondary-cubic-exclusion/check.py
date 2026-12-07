"""Exact two-fixed-row gate, including its global real discriminant sign."""
import sympy as s
X,Y,W,b,e,m,k,n=s.symbols("X Y W b e m k n")
q=s.Rational
P=X**2*(X-2)/4; B=(X-2)*P
K=-X**2*(6*X**2-23*X+21)/12
M=X*(X-1)*(X-2)*(X**2-e*X+m); N=X*M
J=s.integrate(B,X)
def I(T,z):
    return s.integrate(T,(X,0,z))
Z=s.factor(I(X*B,Y)/I(B,Y))
T=(X-b)*B
V=M+k*B-q(5,4)*n*J
A=N/X**2;d=12*s.cancel(A).subs(X,2)
D=s.factor(d+(12*s.cancel(A).diff(X).subs(X,2)+d)*(X-2))
Q=s.cancel((N-K*D)/B)
at=lambda t:t.subs(X,b)
cols=[(b*(b-2)/4,-6*(b-1)/5),(-(b*e-2*b-m)/4,(4*b+e+k-6)/5),
      (b*k+at(Q)-(b+7)*at(D)/4,at(D)-b*n)]
det=lambda x,y:s.expand(x[0]*y[1]-x[1]*y[0])
eqs=[det(cols[0],cols[1]),det(cols[0],cols[2]),s.cancel(I(V,Y)/Y**2)]
A,h=s.linear_eq_to_matrix(eqs,(e,m,k))
F=lambda p:s.factor(p.subs(b,Z))
D0=3*Y**2-15*Y+20
D6=25*Y**6-390*Y**5+2588*Y**4-9312*Y**3+19116*Y**2-21200*Y+9920
detA=F(A.det())
assert s.cancel(detA-3*Y**3*(Y-2)**3*(Y**2-6*Y+10)**2*(5*Y**2-24*Y+30)*D6/(2560*D0**5))==0
# Solve for the constant and linear terms in n; direct coefficient identities.
sol=[]
for i in range(3):
    R=A.copy();R[:,i]=h
    u=s.factor(F(R.det())/detA)
    assert u.diff(n,2)==0
    sol.append(u)
assert all(s.cancel(r)==0 for r in A.subs(b,Z)*s.Matrix(sol)-h.subs(b,Z))
assert [s.factor(u.subs(n,0)) for u in sol]==[2,0,s.factor(4*(1-Z))]
assert s.expand((M+k*B).subs({e:2,m:0,k:4*(1-b)})-4*T)==0
# At the next distinct fixed row only the label Y can contribute to either input.
E=T.subs(X,Y)
row=E*I(V,W)-V.subs(X,Y)*I(T,W)
row=s.factor(row.subs({b:Z,e:sol[0],m:sol[1],k:sol[2]}))
H=s.cancel(row*2304*(Y-2)*D0*D6/
           (n*Y**3*W**2*(W-Y)**2*(Y**2-6*Y+10)))
H=s.Poly(H,W,Y,domain=s.ZZ).as_expr()
assert s.degree(H,W)==2 and s.degree(H,Y)==8
D8=(125*Y**8-2625*Y**7+24710*Y**6-135790*Y**5+475560*Y**4
    -1085368*Y**3+1574864*Y**2-1327440*Y+497600)
disc=-32*(Y-2)**2*(5*Y**2-24*Y+30)**2*(5*Y**2-24*Y+32)*D8
assert s.expand(s.discriminant(H,W)-disc)==0
for p in (D8,D6,D0,Y**2-6*Y+10,5*Y**2-24*Y+30,5*Y**2-24*Y+32):
    assert s.Poly(p,Y).count_roots(-s.oo,s.oo)==0 and p.subs(Y,0)>0
print("Three exact equations at the first truthful row: invertible at all admissible real Y; affine solution in n, with m=0 at n=0.")
print("Two actual columns supported on positive fixed abscissae: second fixed row gives a degree-(8,2) polynomial after the nonzero guards.")
print("Its quadratic discriminant is strictly negative: exact factorization and six exact zero-real-root counts. No all-real scale or ratio survives.")
