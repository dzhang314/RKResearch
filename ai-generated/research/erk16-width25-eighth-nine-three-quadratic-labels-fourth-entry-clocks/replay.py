from fractions import Fraction as F
from poly import ring

k,p,x,l=ring(4)
# Multiplying the actual G(x) by 2(p-1) clears the denominator.
g2=p-1+(2*k*(F(3,2)-p)-1)*(x-1)
S=l*(x-1)*(x-p)
B=k*(x-1)-S
# d2 = 2*p*(p-1)*D, evaluated without any division by x.
d2=2*p*(p-1)*B+2*(p-1)*k*S+p*g2
rhs_c4=(1-k*(p-2)**2)*(x-1)-(p-1)  # [c - xi*G(x)] * 4*(p-1)
res1=3*p*(p-1)*(B+k*S)-x*d2+p*g2
res2=4*p*(p-1)*(B+k*p*S)-x*x*d2-p*rhs_c4
J=3*p*(k-1)+2*(p-k)*x
K=4*p*(k*p-1)+2*(p-k)*x*x
R=(k-1)*x+k*p-1
assert res1==(x-1)*(x-p)*(l*(p-1)*J-p*(k-1))
assert res2==(x-1)*(x-p)*(l*(p-1)*K-p*R)
assert (k-1)*K-R*J == p*(k-1)*(k*p-1)-(p*(k-1)**2+2*k*(p-1)**2)*x
assert d2.sub(2,0)==p*(k-p)*(2*l*(p-1)-1)
# In the k=p arm, the two homogeneous recurrences after removing H:
G=p+(F(1,2)-p)*x
Q=p*(x-1)+F(1,3)*(x-1)*(x-p)
assert G+p*(x-1)==F(1,2)*x
assert F(2,3)*G+Q==F(1,3)*x*x
# In the k=1 arm, the equation for X*delta-H is homogeneous.
G=F(3,2)-x
assert F(2,3)*G+(x-1)==F(1,3)*x
print("Actual three-clock factorizations, linear elimination, zero-clock read, and homogeneous exceptional recurrences: exact.")
