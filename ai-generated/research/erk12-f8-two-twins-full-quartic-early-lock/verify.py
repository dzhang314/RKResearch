"""Exact t/r moment identities and saturation of all recurrence exceptions."""
import sympy as S
Y,r,t,c,U,V=S.symbols("Y r t c U V")
X=S.symbols("X")
q=S.Rational
mu={1:S.Integer(1)}
for j in range(2,6):
    mu[j]=S.factor(j*t*mu[j-1]/(j-c))
def pair(i,mu):
    return (U*((i+1)*mu[i]-i*r*mu[i-1])+V*((i+1)*mu[i+1]-i*r*mu[i]))
def gen(x):
    return U*(x-r/t*(x-1-c))+V*(x*x*t/(x-c)-(x-1)*r)
for j in (2,3,4):
    assert S.cancel(pair(j,mu)/mu[j]-gen(S.Integer(j+1)))==0
assert S.cancel(gen(3)-2*gen(4)+gen(5)-2*V*t*c*c/((3-c)*(4-c)*(5-c)))==0
assert S.cancel((gen(4)-gen(3)).subs(V,0)-U*(1-r/t))==0
# c=2 uses the same formula even when the first moment is zero.
w={1:S.Integer(0),2:S.Integer(1)}
for j in range(3,6):
    w[j]=S.cancel(j*t*w[j-1]/(j-2))
for j in (2,3,4):
    assert S.cancel(pair(j,w)/w[j]-gen(S.Integer(j+1)).subs(c,2))==0
# c=3 first nonzero moment is m3; equations 2,3,4 retain their original scaling.
w={1:S.Integer(0),2:S.Integer(0),3:S.Integer(1),4:4*t,5:10*t*t}
assert S.expand(pair(2,w)-3*V)==0
assert S.cancel(pair(3,w).subs(V,0)-4*U)==0
assert S.cancel(pair(4,w).subs({V:0,U:q(1,4)})-w[4]-(t-r))==0
print("exact original r-pair second difference; regular and c=2,3 give r=t")
# Remaining live c=4 m1,m2,m3=0 test and the sum-cardinal contradiction.
T=(q(1),q(2,5),q(-7,8),q(19,7))
E=S.prod(Y-x for x in T)
M=S.Matrix([[x**k/S.diff(E,Y).subs(Y,x)for x in T]for k in range(3)])
assert M.rank()==3 and M*S.ones(4,1)==S.zeros(3,1)
assert S.integrate(X*X*(X-1),(X,0,1))==-q(1,12)
assert S.Poly((Y-r)*Y**4,Y).degree()==5
print("reciprocal-cofactor singular mode and exact continuous final contradiction -1/12")
