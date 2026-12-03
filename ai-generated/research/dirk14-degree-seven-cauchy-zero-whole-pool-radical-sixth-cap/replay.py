import sympy as S
T,Y=S.symbols("T Y")
D=S.sqrt(6)
s,z=(6+D)/10,(6-D)/10
J=lambda f:S.Poly(f,T).integrate().eval(Y)
view=lambda f:S.cancel(f,extension=D)
ks,kz=s**3*(2*z-s),z**3*(2*s-z)
Ns=J(T*(T-z)*(T-1)*(T-Y))
Nz=J(T*(T-s)*(T-1)*(T-Y))
Ds=s*(s-z)*(s-1)*(s-Y)
Dz=z*(z-s)*(z-1)*(z-Y)
assert view(ks*Ns*Dz+kz*Nz*Ds+S.Rational(81,125000)*Y**3*(Y-1)**3)==0
assert view(ks*Ns/Ds+kz*Nz/Dz-
            9*Y**3*(Y-1)**3/(100*(Y-s)*(Y-z)))==0
print("Both the undivided and guarded original sixth MG identities factor exactly.")
