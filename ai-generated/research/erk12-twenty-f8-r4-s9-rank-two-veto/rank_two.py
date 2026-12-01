"""Exact original third-receiver rank and both surviving scalar normalizations."""
import sympy as s
F=s.Rational
Y,l,t,z,r,A=s.symbols('Y ell t z ratio alpha')
B=Y*(Y-1);G=B*(Y-F(1,2))
ip=lambda f,x:s.integrate(f,(Y,0,x))
I=lambda x:s.Matrix([[F(1,j+1)*x**(j+1)for j in range(1,5)]])
E=lambda x:s.Matrix([[x**j for j in range(1,5)]])
def matrix(ell,rat,al):
    be=rat*(1-t)/(1-ell)
    L=[(z-t)*(z-1)/((ell-t)*(ell-1)),(z-ell)*(z-1)/((t-ell)*(t-1)),
       (z-ell)*(z-t)/((1-ell)*(1-t))]
    U=E(t)-be*E(ell)+al*E(1)
    V=rat*L[0]*I(ell)+L[1]*I(t)-al*(1-ell)/(t-ell)*L[2]*I(1)
    return s.Matrix.vstack(U,V,I(z)).applyfunc(s.factor)
def saturated(M,J,v,pure):
    n=s.fraction(s.factor(M[:,list(J)].det(method='domain-ge')))[0]
    _,fs=s.factor_list(n)
    S=[(p,k)for p,k in fs if v in p.free_symbols]
    assert len(S)==1 and S[0][1]==1
    p=S[0][0]
    u=s.factor(n/(pure*p))
    assert u.is_Rational and u!=0
    return p
be=r*(1-t)/(1-l)
gam=(ip(G,t)-be*ip(G,l))/G.subs(Y,l)
al=s.factor((gam*B.subs(Y,l)-ip(B,t)+be*ip(B,l))/ip(B,1))
M=matrix(l,r,al)
p0=saturated(M,(0,1,2),r,(t-1)*(z-1)*z**2*(z-l)*(z-t))
p3=saturated(M,(1,2,3),r,(t-1)*(z-1)*z**3*(z-l)*(z-t))
C=l*l-4*l+1
K=lambda x:C*x+l*l+l
expected=-4*z*(2*l-1)**4*t**6*l**8*K(z)*(z-t)**2*(t-l)**4
assert s.factor(s.resultant(p0,p3,r)-expected)==0
T=-(l*l+l)/C
H=-l**3*C*r+t*t*((l*l+5*l-2)*t+3*l-9*l*l)
assert s.factor(p3.subs(z,T)+t*t*(t-l)*(2*l-1)*H/C)==0
rf=t*t*((l*l+5*l-2)*t+3*l-9*l*l)/(l**3*C)
assert s.factor(p0.subs(z,T).subs(r,rf)+2*t**3*(t-l)**2*(l+1)*(2*l-1)**2*K(t)/(l*C**2))==0
print('regular first: true third resultant forces z=T(ell), then a live ratio minor forces t=z')
# Could an actual matched third row use a nonzero combination of the two donors?
b0=G.subs(Y,t)/G.subs(Y,l)
ratio=b0*(1-l)/(1-t)
aa=al.subs(r,ratio)
U=lambda f:s.factor(f.subs(Y,t)-b0*f.subs(Y,l)+aa*f.subs(Y,1))
H2=2*l*t+3*l-t-1
H4=10*l*l*t-5*l*l-19*l*t-8*l+7*t+3
assert s.factor(U(Y**2-F(2,3)*Y)+t*(t-l)*(t-1)*H2/(2*l-1)**2)==0
assert s.factor(U(Y**4-F(2,5)*Y)-2*t*(t-l)*(t-1)*H4/(5*(2*l-1)**2))==0
assert s.factor(H4.subs(t,(1-3*l)/(2*l-1))+2*(2*l-1)*(5*l-2))==0
assert ((1-3*l)/(2*l-1)).subs(l,F(2,5))==1
print('matched third: exact kernel tests rule out the nonsterile option (it would give t=1)')
# Half-first: keep the actual free second tap, encoded by alpha.
m=matrix(F(1,2),8*t*t*(1-t),A)
pure=(z-1)*(2*z-1)*z**2*(z-t)
q0=saturated(m,(0,1,2),A,pure)
q1=saturated(m,(0,1,3),A,pure)
answer=8*(z-1)*z*(t-1)**4*t**5*(2*t-1)**5*(z-t)**2
assert s.factor(s.resultant(q0,q1,A)-answer)==0
print('half-first: exact resultant in the still-free second-tap parameter has only forbidden factors')
