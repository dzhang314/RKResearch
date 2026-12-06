import sympy as S
a,d,X,Y,h,N,s,t=S.symbols('a d X Y h N s t');p=h+N+2
L2=a*d*(X-a)*(X-d)-d*(1-a)*Y*(X-d)+(1-a)*(1-d)*Y*(Y-a)
L3=a*a*d*d*X*(X-a)*(X-d)-d*d*(1-a)*Y**2*(X-d)+(1-a)*(1-d)*(a+d)*Y**2*(Y-a)
def E(poly,r,q):return S.cancel(sum(c*r/(r+j)*S.rf(r+1,i+j)/S.rf(r+q+1,i+j) for (i,j),c in S.Poly(poly,X,Y).terms()))
K0=E(L2,h,N);K1=E(L3,h-1,N);K2=E(L3,N-1,h).subs({a:1-d,d:1-a},simultaneous=True)
lam=(h+1)/p; alpha=(h+2)/p
f=(h+1)*(alpha-a-d)+(p-1)*a*d;T=h*(lam-a-d)+(p-1)*a*d
G=h*(alpha-d);J=h*(lam-a);V=N*(lam-d)
E0=a*d*f-d*(1-a)*G+(1-a)*(1-d)*J
E1=d*d*(h*a-h+1)*f+(h-1)*(1-a)*(1-d)*J
E2=(1-a)**2*(1-N*d)*T-(N-1)*a*d*V
assert S.cancel(E0-(p-1)*K0)==0
assert S.cancel(a*E1-(p-1)*((p-2)*K1-(h-1)*d*K0))==0
assert S.cancel((1-d)*E2-(p-1)*((p-2)*K2-(N-1)*(1-a)*K0))==0
assert S.expand(L2.subs({X:1-Y,Y:1-X,a:1-d,d:1-a},simultaneous=True)-L2)==0
print('Reduced K equations and L2 reflection exact.')
A=N*h*s*s*t*t-h*s*s*t+h*(h+1)*s*s-N*s*t*t+(2-N*h)*s*t-h*(N+1)*s+N*(N+1)*t*t-N*(h+1)*t
D=(N*(h*h-h-1)*t**3+(-2*h*h+h+2)*t*t+h*(2*h*h-h-3)*t+h*(h*h-1))*s+(-N*N*h+N*N-2*N*h+N)*t**3+(2*N*h-N+4*h)*t*t+(-2*N*h*h+3*N*h-2*h*h+3*h)*t-N*h*h+N*h-h*h+h
F=D.subs({h:N,N:h,s:t,t:s},simultaneous=True)
sub={a:1/(1+s),d:t/(1+t)}
assert S.cancel(p*(1+s)**2*(1+t)**2*E0.subs(sub,simultaneous=True)-A)==0
assert S.cancel(p*(1+s)**2*(1+t)**3*E1.subs(sub,simultaneous=True)-(s*D+t*A))==0
assert S.cancel(p*(1+s)**3*(1+t)**2*E2.subs(sub,simultaneous=True)-(t*F+s*A))==0
assert S.expand(A-A.subs({h:N,N:h,s:t,t:s},simultaneous=True))==0
print('Fractional transforms and reflection exact.')
P=S.Poly(S.cancel(S.resultant(D,A,s)/(t*h*p)),t,h,N,domain=S.ZZ)
Q=S.Poly(S.cancel(-S.resultant(D,F,s)/p),t,h,N,domain=S.ZZ)
assert (P.degree(t),P.degree(h),P.degree(N))==(7,5,4)
assert (Q.degree(t),Q.degree(h),Q.degree(N))==(10,9,7)
degree_h=P.degree(h)*Q.degree(t)+Q.degree(h)*P.degree(t)
assert degree_h==113
print('Exact integer resultant divisions, degrees P=(7,5,4), Q=(10,9,7); R has h-degree at most113.')
# Jacobian checks
at={a:lam,d:0}
assert S.cancel(S.diff(K1,d).subs(at,simultaneous=True))==0
assert S.cancel(S.diff(K1,a).subs(at,simultaneous=True)+lam*(h-1)*(1-lam)*h/((p-2)*(p-1)))==0
assert S.cancel(S.diff(K0,d).subs(at,simultaneous=True)-(1-N*h*(h+2))/(p*p*(p-1)))==0
at={a:1,d:0}
assert S.cancel(S.diff(K1,d).subs(at,simultaneous=True))==0
assert S.cancel(S.diff(K2,a).subs(at,simultaneous=True))==0
assert S.cancel(S.diff(K1,a).subs(at,simultaneous=True)-(h-1)*h*(1-lam)/((p-2)*(p-1)))==0
assert S.cancel(S.diff(K2,d).subs(at,simultaneous=True)+(N-1)*N*lam/((p-2)*(p-1)))==0
assert S.cancel(K0.subs(a,1)-d*N*(d-lam)/(p-1))==0
assert S.cancel(K0.subs(d,0)-(1-a)*h*(lam-a)/(p-1))==0
print('Endpoint restrictions and local Jacobians exact.')

assert S.cancel(p*(p-1)*K0.subs(a,0)-h*(p*d*d-(2*h+3)*d+h+1))==0
assert S.expand((2*h+3)**2-4*p*(h+1)-(1-4*N*(h+1)))==0
print('a=0 (and reflected d=1) impossible by strictly negative quadratic discriminant.')
for a0,d0 in ((lam,0),(1,0),(1,lam)):
    for K in (K0,K1,K2):assert S.cancel(K.subs({a:a0,d:d0},simultaneous=True))==0
print('All three listed finite roots verified exactly.')
def result_at(h0):
    PP=P.eval(h,h0);QQ=Q.eval(h,h0)
    assert PP.degree(t)==7 and QQ.degree(t)==10
    return S.Poly(S.resultant(PP.as_expr(),QQ.as_expr(),t),N,domain=S.ZZ)
# A finite-difference certificate for every integer h,N>=4.
values=[-result_at(h0).shift(4) for h0 in range(4,4+degree_h+1)]
assert values[0].eval(0)>0
nonzero=0
for i in range(degree_h+1):
    q=values[0]
    assert all(c>=0 for c in q.all_coeffs()),i
    nonzero+=int(not q.is_zero)
    values=[b-a for a,b in zip(values,values[1:])]
assert nonzero==77
print('114 exact univariate resultants: all 114 forward differences coefficientwise nonnegative, 77 nonzero; initial constant positive.')
r2=result_at(2);r3=result_at(3)
for R,n0 in ((r2,6),(r3,4)):
    q=-R.shift(n0)
    assert q.eval(0)>0 and all(c>=0 for c in q.all_coeffs())
for R,n0 in [(r2,2),(r2,3),(r2,4),(r2,5),(r3,3)]:assert R.eval(n0)>0
print('Both small-head half-lines and all five remaining pairs certified nonzero; reflection covers all h,N>=2.')
