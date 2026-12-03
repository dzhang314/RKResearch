"""Independent exact algebra of two-live feeder transfer and original scalar offsets."""
from sympy import Rational as Q, cancel, expand, integrate, symbols

X,A,B,S,a,b,u,v,K0,K1,k,M,L8,L7=symbols("X A B S a b u v K0 K1 k M L8 L7")
tau=3*B-2*A
wa=A*A*tau/(2*S*B)
wb=B*B/(2*S)
ba=A*A*(A-B)/(B*B)
assert cancel(B*ba+S*wa-A*A/2)==0
d2a=B*B*ba+S*S*wa-A**3/3
d2b=S*S*wb-B**3/3
assert cancel(d2a-wa*(S*S-2*S*B/3))==0
assert cancel(d2b-wb*(S*S-2*S*B/3))==0
ar=1-A;br=1-B
C=(wa*(X-br)/A-wb*(X-ar)/B)/(ar-br)
assert cancel(S*C-(A+(2*A-B)*(X-1)/(2*B)))==0
assert cancel(wb*ba/(wa*(ar-br))+B/tau)==0
AA=(K0*u+K1*v)/(u*(a-b))
BB=-(K0*u+K1*v)/(v*(a-b))
assert cancel(u*AA+v*BB)==0
assert cancel(a*u*AA+b*v*BB-(K0*u+K1*v))==0
l7=b+k+(K1*v)*(a-b)/(K0*u+K1*v)
assert cancel(a*a*u*AA+b*b*v*BB-(a*K0*u+b*K1*v)-(K0*u+K1*v)*(l7-k))==0
# With t size seven and genuine degree-eight p_t, the original
# m=3 scalar terms have these degree-twelve coefficients.
p7,p8,x0,c11=symbols("p7 p8 x0 c11")
p=p8*X**8+p7*X**7
P=(1-X)**4*p/4-(1-X)**3*integrate(p,(X,0,X))
assert expand(P).coeff(X,12)==Q(13,36)*p8
# Ordinary cardinal degree-13 division after the degree-12 offset.
f=X**12+c11*X**11+x0
assert expand(X**13-(X-c11)*f).coeff(X,12)==0
print("exact signed d1/d2 and actual two-feed B scaling/amplitude ratios")
print("exact original mark-zero/one/two elimination and degree-twelve C4 coefficient 13/36")
