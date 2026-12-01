from sympy import expand, symbols
a,z,u,v,p,k,R,Q,P,s,r,q,g,Hr,Hq,Hp,D0,D1,D2,E0,E1=symbols(
 "a z u v p k R Q P s r q g Hr Hq Hp D0 D1 D2 E0 E1")
bH=R*Hr+Q*Hq+P*Hp
bY=z*R*Hr+u*Q*Hq+v*P*Hp
gH=(r-p*s)*Hr+q*Hq+g*Hp+E0
gY=z*(r-p*s)*Hr+u*q*Hq+v*g*Hp+E1
qMatch=k*Q-q
Pstep=(v-z)*(g-k*P)*Hp-(z*E0-E1)
assert expand(gY-z*gH-k*bY+z*k*bH+(u-z)*Hq*qMatch-Pstep)==0
b2=2*(R+Q+P)-z**2
b3=3*(R*z+Q*u+P*v)-z**3
b4=4*(R*z**2+Q*u**2+P*v**2)-z**4
g2=2*(s+r+q+g+D0)-a**2
g3=3*((s+r)*z+q*u+g*v+D1)-a**3
g4=4*((s+r)*z**2+q*u**2+g*v**2+D2)-a**4
M=a**2*(a-z)**2-(4*D2-6*z*D1+2*z**2*D0)-2*(v-z)*(2*v-z)*(g-k*P)
assert expand(-g4+2*z*g3-z**2*g2+k*b4-2*z*k*b3+z**2*k*b2-2*(u-z)*(2*u-z)*qMatch-M)==0
F=Hp*a**2*(a-z)**2-Hp*(4*D2-6*z*D1+2*z**2*D0)-2*(2*v-z)*(z*E0-E1)
assert expand(Hp*M+2*(2*v-z)*Pstep-F)==0
B,bi,eta,yi,hi=symbols("B bi eta yi hi")
early=(v*(4*yi**2-6*z*yi+2*z**2)*eta*bi*yi-2*(2*v-z)*(z-yi)*eta*hi)
explicit=2*eta*(yi-z)*(v*bi*yi*(2*yi-z)+(2*v-z)*hi)
assert expand(early-explicit)==0
print("earlier compensation kernel elimination, confluent residual, and original coefficient check passed")
