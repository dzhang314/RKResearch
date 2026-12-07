"""One-rank-two census, primitive identity, and the early mismatch kernel."""
from itertools import product
import sympy as s
X,a,z,v,k,delta,x,y=s.symbols('X a z v k delta x y')
P=X**2*(X-2)/4;B=(X-2)*P;H=s.integrate(B,X);J=5*H/4;K=-X**2*(6*X**2-23*X+21)/12
Q=(X-a)*s.diff(B,X)
assert s.expand(s.integrate(Q,X)-(X-a)*B+H)==0
assert s.expand(H-X**3*(3*X**2-15*X+20)/60)==0
assert J.subs(X,2)==s.Rational(1,3)
assert s.discriminant(s.cancel(J/X**3),X)<0
assert s.expand(K-J+(X+7)*B/4)==0
records=[(nv,nchi,n2) for nv,nchi,n2 in product(range(8),repeat=3) if nv+nchi+2*n2==7 and nv+n2>=4 and n2==1]
assert sorted(records)==[(3,2,1),(4,1,1),(5,0,1)] and all(sum(r)==6 for r in records)
print('All three local inventories with one rank-two fibre have exactly six pure-active labels. The masked Q primitive is (X-a)B-H.')
# True clean scalar moment of K, plus the cubic correction v.
chi=k-(z+7)*(z-2)*v/4
ms=s.integrate(K,X).subs(X,z)+sum(s.Poly(K,X).nth(j)*co for j,co in [(1,2*v),(2,4*v/3),(3,(2-z)*v),(4,4*(chi-(s.Rational(4,3)+z*z-2)*v)/5)])
G=ms+v-(z-2)*(6*z-17)*v/3-(z-3)*chi
assert s.cancel(G.subs(k,J.subs(X,z)).subs(v,(B.subs(X,z)+delta)/(z-2))-delta*z*(z-2)/4)==0
assert s.cancel(G.subs(k,J.subs(X,z)).subs(z,2))==0
print('The genuine sixth-grade G is zero at alignment and on both early resonance profiles. At any nonzero mismatch b != 2, its value is delta*b*(b-2)/4, including v_b=0.')
assert s.Poly(s.cancel(B/X**2),X).gcd(s.Poly(s.cancel(J/X**2),X)).degree()==0
q0,q1,q2,d0,d1=s.symbols('q0 q1 q2 d0 d1');q=q0+q1*X+q2*X**2;l=d0+d1*X
N=X**2*(X-1)*(X-2)*(X-x)*(X-y)
sol=s.solve(s.Poly(s.cancel((B*q+J*l-N)/X**2),X).all_coeffs(),(q0,q1,q2,d0,d1),dict=True)
assert len(sol)==1 and s.expand(sol[0][q0]-2*x*y)==0
print('The unique BQ2+JD1 lift of the four-label kernel has Q2(0)=2xy. Its value at the changed origin is nonzero, so that row also completes the seventh pure rank.')
print('The first U cannot share the first S label or any earlier active fibre under the one-rank-two budget; the resulting nonzero commutator contradicts the completed rank. Only D2=0 with two or three rank-two fibres remains in the solitary chart.')
