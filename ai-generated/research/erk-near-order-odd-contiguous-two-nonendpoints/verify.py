import sympy as s
h,p,a,b,v,w,Lv,La,Lb=s.symbols('h p a b v w Lv La Lb')
S0=Lv+La+Lb
S1=(a-v)*La+(b-v)*Lb
D2=(b-a)*(b-v)*Lb
assert s.cancel(D2/(b-v)-S1+(a-v)*(S0-Lv))==0
A,B=s.symbols('A B')
mu=lambda n:s.rf(A,n)/s.rf(A+B,n)
S=2*(A+1)/(A+B+2)
P=A*(A+1)/((A+B+1)*(A+B+2))
assert s.factor(mu(2)-S*mu(1)+P)==0
assert s.factor(mu(3)-S*mu(2)+P*mu(1))==0
# Effective moments at orders h+1, h+2 (vector degrees h+1,h+2).
assert s.simplify(s.factorial(h+2)/(h+1)-b*p*s.factorial(h+1)/(h+1)-s.factorial(h)*(h+2-p*b))==0
assert s.simplify(s.factorial(h+2)/(h+2)-a*p*s.factorial(h+1)/(h+1)-s.factorial(h)*(h+1-p*a))==0
K=b*(h+2-p*b)-(1-b)*(h+1-p*a)
for oddp,sumroot,prodroot,rem,res in [
 (2*h+5,2*(h+2)/(2*h+5),(h+1)/(2*(2*h+5)),-(h+3)*(2*b-1),-(h+3)**2/(2*h+5)),
 (2*h+3,2*(h+2)/(2*h+3),(h+2)/(2*(2*h+3)),-2*(h+2)*b+h+3,-(h*h+4*h+5)/(2*h+3))]:
 Q=b*b-sumroot*b+prodroot
 Kb=K.subs(p,oddp).subs(a,sumroot-b)
 assert s.factor(s.rem(Kb,Q,b)-rem)==0
 assert s.factor(s.resultant(Kb,Q,b)-res)==0
 assert res!=0
print('Both Gauss compatibility resultants verified')
R=2*p*a*b-p*(a+b)+h+2
assert s.factor(R.subs(b,(h+2)/p).subs(p,2*h+3))==a
# Last tail mixed moment: h!/(2h+2)! divided by W=(h+1)!/(2h+3)!.
assert s.simplify(s.factorial(h)/s.factorial(2*h+2)*s.factorial(2*h+3)/s.factorial(h+1)-(2*h+3)/(h+1))==0
print('Balanced nonzero tail projection and all support/moment identities verified')
