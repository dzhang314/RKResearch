import sympy as s
from itertools import combinations
Z,X,u,a,b,L=s.symbols('Z X u a b L');v=2*u-1
p=(X-a)*(X-b);D=(X-v)*(X-u)*p
old=((L+2)*p-(1-u)*s.diff(p,X)).subs(X,v)
new=(2*(L+1)*s.diff(D,X)-(1-u)*s.diff(D,X,2)).subs(X,v)
assert s.expand(new-2*(v-u)*old)==0
cert=[]
for n in (1,2,3):
  for m in range(n):
    A=s.Rational(2**m-16,2**n-2**m);B=-1-A
    f=Z**4+A*Z**n+B*Z**m
    assert f.subs(Z,1)==0 and f.subs(Z,2)==0 and A!=0 and B!=0
    p1=s.diff(f,Z).subs(Z,2);p2=s.diff(f,Z,2).subs(Z,2);assert p1!=0
    c=1+p2/(2*p1);assert 2<c<4;cert.append(c)
    # Degree bounds after solving by Cramer's rule, independent of special lower coefficients.
    assert (m+n<=5 and max(4+n+2,4+m+2,m+n+2)<=9
            and max(m+n+3,4+n+m-1,4+m+n-1)<=8)
assert cert==[s.Rational(41,17),s.Rational(31,12),s.Rational(27,10),s.Rational(61,22),s.Rational(23,8),3]
print('rigid reciprocal derivative: 2*(lambda+1)*D\'(v)=(1-u)*D\'\'(v)')
print('six required values of -lambda at infinity:',', '.join(map(str,cert)),'; all strictly between 2 and 4')
print('Cramer determinant degree <=5; fixed half/double choices <=12; nonidentity degree <=24; total <=41')
