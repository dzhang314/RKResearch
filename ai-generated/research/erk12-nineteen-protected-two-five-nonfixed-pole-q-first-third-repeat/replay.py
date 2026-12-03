"""Characteristic-zero clean-row factor for the q-first pole geometry."""
import sympy as s

X, z, r, V, W = s.symbols("X z r V W")
p1,p2,pz,pr = s.symbols("p1 p2 pz pr")
P=3*z*z-15*z+20
S5=-(X*(z-2)**2+z*z-7*z+12)/P
Sv=3+3*(X-2)*(z-2)**2/P
L=-(X-2)*(3*z-8)/P
W0=lambda x: -s.Rational(1,12)*x**3*(3*x*x-15*x+20)
WD=lambda x: s.Rational(1,3)*x*x*(x-1)*(3*x-7)
Wp=-s.Rational(4,3)
Wq=W0(z)
Vz=z*z*(2-z)
m1=(r*r-V)/2
m2=(r**3-V)/3
m3=(r**4+V*(r-2))/4
Wu=r**5-5*((z+3)*m3-(3*z+2)*m2+2*z*m1)+V*(r*r+r-3)
az=(W+p1-(r-2)*V*pr)/((z-2)*Vz)
ap=(p1+Vz*az+V*pr)/4
raw=az*WD(z)+(p2-ap)*Wp+(pz-az)*Wq+pr*Wu
expanded=(-(z+3)*W/4+sum(W0(i)*q for i,q in
                         zip((1,2,z,r),(p1,p2,pz,pr)))+
          (1-z)*p1/4+(r-2)*(r-z)*(V+5*r*r*(r-2)/4)*pr)
assert s.cancel(raw-expanded)==0
assert s.cancel(Sv+3*S5)==0
assert s.cancel(3*S5+1-L+X)==0
K=X*(X-2)*(X-z)
Er=(X-1)*K
Br=s.integrate(s.expand(Er), X)
B1=s.integrate(s.expand(X*Er), X)
D=S5+(3+z+r)/5
Bstar=B1+(5*S5+3+z)*Br
J=s.Rational(5,2)*((z-2*X)*Br+B1)+5*K*K/8-X**4*(X*X-6*X+10)/24
assert s.cancel(J)==0
constant=(5*S5/2-s.Rational(5,2)-5*L)*Br+5*K*K/8-X**4*(X*X-6*X+10)/24
assert s.cancel(constant+5*Bstar/2)==0
assert s.cancel(S5/2-s.Rational(1,2)-L-(z-r)/2+5*D/2-(r-X))==0
Chi=z+2+1/(5*(r-1))-V/(5*r*(r-1))
Cstar=Chi-3*(3+z+r)/5
assert s.cancel((V+r*r*(r-2))/(r*(r-1))-(2*z-2*r-5*Cstar))==0
print("q-first clean residual = (r−X)(W−5 J E_r(X))")
