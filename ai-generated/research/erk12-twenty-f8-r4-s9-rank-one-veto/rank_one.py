"""True rank-one third/fourth receiver factors including a zero third carrier."""
import sympy as s
F=s.Rational
Y,l,t,z,w,u,rho=s.symbols('Y ell t z w ratio rho')
primitive=lambda f,x:s.integrate(f,(Y,0,x))
I=lambda x:s.Matrix([[F(1,j+1)*x**(j+1)for j in range(1,5)]])
E=lambda x:s.Matrix([[x**j for j in range(1,5)]])
g=Y*(Y-rho)*(Y-rho/2)
assert s.factor(primitive(g,t)-t*t*(t-rho)**2/4)==0
f=Y*(Y-l);g1=Y*f
assert s.factor(primitive(f,t)*primitive(g1,l)-primitive(g1,t)*primitive(f,l)-l**3*t*t*(t-l)**2/24)==0
M=s.Matrix.vstack(E(t)-u*E(l),u*(t-z)*I(l)+(z-l)*I(t),I(z))
def minor(J,j):
    n=s.fraction(s.factor(M[:,list(J)].det(method='domain-ge')))[0]
    _,f=s.factor_list(n)
    [p]=[p for p,e in f if u in p.free_symbols and e==1]
    k=s.factor(n/(p*z**j*(z-l)*(z-t)))
    assert k.is_Rational and k!=0
    return p
p=minor((0,1,2),2);q=minor((1,2,3),3)
C=l*l-4*l*t+t*t
K=C*z+l*t*(l+t)
assert s.factor(s.resultant(p,q,u)+6*l**7*t**7*z*(t-l)**4*(z-l)*(z-t)*K)==0
Z=-l*t*(l+t)/C
H=u*l**3*(2*t-l)+t**3*(t-2*l)
assert s.factor(p.subs(z,Z)+(t-l)*(l*l*u+t*t)*H/C)==0
assert s.factor(q.subs(z,Z)+(t-l)*(l**4*u+t**4)*H/C)==0
U=t**3*(2*l-t)/(l**3*(2*t-l))
b=Y*(Y-rho)
A=b.subs(Y,l)*(primitive(Y*b,t)-U*primitive(Y*b,l))-(Y*b).subs(Y,l)*(primitive(b,t)-U*primitive(b,l))
assert s.factor(A-l*t*t*(t-l)**2*(l-rho)*(t-rho)/(2*(2*t-l)))==0
print('exact original third projection forces the noncollision law for z, carrier ratio, and second clock rho')
# Normalize local ell to one; no forward quadrature scaling.
T=t;C=T*T-4*T+1
Z=-T*(T+1)/C
U=T**3*(2-T)/(2*T-1)
Ut=E(T)-U*E(1)
V=lambda x:(T-x)/(T-1)*I(1)+(x-1)/((T-1)*U)*I(T)
M=s.Matrix.vstack(V(Z),Ut)[:,:2]
assert s.factor(M.det()-T*(T-1)*(T+1)*C/(6*(T-2)*(2*T-1)))==0
a,b=M.T.inv()*I(Z)[:,:2].T
a,b=s.factor(a),s.factor(b)
q= T**3*(T-2)*(T+1)**2*(5*T*T-14*T+5)/C**4
assert s.factor(a-q)==0
assert (I(Z)-q*V(Z)-b*Ut).applyfunc(s.factor)==s.zeros(1,4)
Uz=E(Z)-q*E(1)
D=s.Matrix.vstack(Ut,Uz,I(w),V(w)).det()
known=-T**3*w*w*(T-1)**3*(T+1)*(T-w)*(w-1)*(C*w+T*T+T)**2/(10*C**4)
assert s.factor(D-known)==0
print('third original two-row minor live independently of the value (even zero) of S_z')
print('exact fourth original determinant has only collisions w=0, ell, t, z')
