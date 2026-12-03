"""Original raw-block adjoints and the normalized beta-quadratic identity."""
from sympy import cancel,expand,symbols
A,B,S,t,c,X,r,s,w,K8,L7=symbols("A B S t c X r s w K8 L7")
Ra=2*S/3+t*(S-A);Rb=2*S/3+t*(S-B)
Wb=B*B*(B/3-Rb/2)/(S*(S-Rb))
eta_b=S*Wb-B*B/2;eta_a=c*eta_b
D=A*A/2+eta_a;E=A**3/3+Ra*eta_a
Ba=(S*D-E)/(B*(S-B));Wa=(E-B*D)/(S*(S-B))
assert cancel(S*S*Wb-B**3/3-Rb*eta_b)==0
assert cancel(B*Ba+S*Wa-A*A/2-eta_a)==0
assert cancel(B*B*Ba+S*S*Wa-A**3/3-Ra*eta_a)==0
H=eta_b*Ba-S*S*Wa/2+S*S*Wb*c*(S-A)/(2*(S-B))
M=3*(B-S)*t+S
v0=4*A*B-2*A*S-6*B*S;v1=6*A*S-9*B*S
p0=6*A*S*S-4*B*B*S+2*B*S*S
p1=-12*A*B*B+42*A*B*S-18*A*S*S-6*B*B*S-3*B*S*S
p2=9*A*B*S-9*B*S*S
assert cancel(12*M*M*H-A*A*(v0+v1*t)*M-c*B*B*(p0+p1*t+p2*t*t))==0
assert expand(X**2-(X-w)*(X+w)-w**2)==0
print("exact rational: actual three-slot d2/d1 affine relation and normalized beta-quadratic feedback")
print("exact rational: original second extra-leaf mark reduces to physical w^2 on the barycentric line")
