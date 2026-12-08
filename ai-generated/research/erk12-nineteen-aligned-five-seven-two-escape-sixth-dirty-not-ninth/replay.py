import sympy as z
X,r,s,k=z.symbols('X r s k')
def need(x,label):
    if not bool(x): raise RuntimeError(label)
def ident(x,label): need(z.cancel(x)==0,label)
def inputs(rr):
    D=(4-2*rr)*X*X-3*X+rr
    H2=X*X+(-z.Rational(1,2)-(rr+1)*k/rr)*X+k
    H4=(X-1)*(X-rr)*H2
    H=X*(X-1)*(X-rr)
    M=X**3*(6*X*X-15*X+10)
    R=M.subs(X,rr); kap=30*(s-rr)/(rr-1)
    Ps=[H*D,H*(X-z.Rational(1,2))*(X-s),-M+kap*H*(X-z.Rational(1,2))]
    Js=[z.integrate(z.expand(P),X) for P in Ps]
    Ls=[z.factor(J.subs(X,1)+(X-1)*(J.subs(X,rr)/R-J.subs(X,1))/(rr-1)) for J in Js]
    rho=rr/(2*k*rr-4*k+rr); ks=-30*rho*(s-rr)/(rr-1)
    return D,H4,M,Js,Ls,ks
def determinants(Us,Ls):
    ns=[]
    for i,j in [(0,1),(0,2),(1,2)]:
        det=z.cancel((Us[i]*Ls[j]-Us[j]*Ls[i])/(X-s))
        num,den=det.as_numer_denom()
        need(X not in den.free_symbols,'actual polynomial determinant denominator')
        ns.append(z.Poly(num,X,r,s,k).primitive()[1].as_expr())
    return ns
def matrix(ns):
    return z.Matrix([[z.Poly(N,X).coeff_monomial(X**j) for j in range(3)] for N in ns])
# Linear D, original r=2.
D,H4,M,Js,Ls,ks=inputs(z.Integer(2))
root=z.Rational(2,3); Us=[]
for J,L in zip(Js,Ls):
    lead=z.Poly(J-M*L,X).coeff_monomial(X**6)
    v0=z.cancel((J-M*L).subs(X,root)/H4.subs(X,root)-lead*root**2)
    vs=z.cancel(ks*L.subs(X,s)-lead*s**2)
    U=z.cancel(lead*X**2+v0+(X-root)*(vs-v0)/(s-root))
    Us.append(U)
    ident(U.subs(X,s)-ks*L.subs(X,s),'linear s calibration')
    ident(((H4*U-(J-M*L)).subs(X,root)),'linear D residue')
ns=determinants(Us,Ls)
Ldet=z.factor(matrix(ns).det())
expected=384*(s-2)*(s+2)*(3*s-7)*(3*s-2)
need(z.expand(Ldet-expected)==0 or z.expand(Ldet+expected)==0,'linear determinant')
for ss in [-2,z.Rational(7,3)]:
    pols=[z.Poly(N.subs(s,ss),X) for N in ns]
    gg=z.gcd(z.gcd(pols[0],pols[1]),pols[2]).monic()
    need(gg.as_expr()==X-ss,'linear specialized residual gcd')
print('linear sixth-dirty exclusion: determinant and both specialized gcds PASS')
# Quadratic D, actual r!=2.
D,H4,M,Js,Ls,ks=inputs(r)
Q0=6*r*r-15*r+10
Kb=2*k*r-4*k+r
Hi=(16*X*r**4-48*X*r**3+24*X*r*r+22*X*r-12*X+12*r**4-16*r**3+10*r*r-16*r+9)/(r*(r-1)**3*Kb)
ident(z.rem(z.expand(H4*Hi-1),D,X),'explicit guarded H4 inverse')
Us=[]
for J,L in zip(Js,Ls):
    Ul=z.cancel(z.rem(z.expand(Hi*z.rem(z.expand(J-M*L),D,X)),D,X))
    U=z.factor(Ul+z.cancel((ks*L.subs(X,s)-Ul.subs(X,s))/D.subs(X,s))*D)
    Us.append(U)
    ident(U.subs(X,s)-ks*L.subs(X,s),'quadratic s calibration')
    ident(z.rem(z.expand(H4*U-(J-M*L)),D,X),'quadratic D residue')
v=z.Matrix([z.Poly(L,X).coeff_monomial(1) for L in Ls]).cross(z.Matrix([z.Poly(L,X).coeff_monomial(X) for L in Ls]))
Usum=z.factor(sum(x*y for x,y in zip(v,Us)))
ident(sum(x*y for x,y in zip(v,Ls)),'affine cross combination')
ident(Usum.subs(X,s),'cross combination root')
den=360*(r-1)*Q0*Kb*(-D.subs(X,s))
C=z.cancel(-z.diff(Usum,X).subs(X,s)*den/(r*(r-s)))
A=z.cancel(z.Poly(Usum,X).coeff_monomial(X*X)*den/r)
need(k not in C.free_symbols and k not in A.free_symbols,'k-independent coefficients')
need(all(c.q==1 for c in z.Poly(C,r,s).coeffs()) and all(c.q==1 for c in z.Poly(A,r,s).coeffs()),'integer coefficient gates')
ns=determinants(Us,Ls)
Ddet=z.factor(matrix(ns).det())
expected=48*r**5*(r-1)**5*(r-s)*Q0*(6*r*r-13*r+8)*(-D.subs(X,s))*C
need(z.expand(Ddet-expected)==0 or z.expand(Ddet+expected)==0,'quadratic determinant')
print('quadratic residual coefficient determinant and double-root gate PASS')
ident(A-C-r*(r-1)**2*(18*r**3-31*r*r+14*r-2*r*r*s-6*r*s+8*s),'coefficient difference')
sv=r*(18*r*r-31*r+14)/(2*(r+4)*(r-1))
f6=324*r**6-1764*r**5+3749*r**4-3741*r**3+1477*r*r+154*r-200
ident(C.subs(s,sv)-r*r*(2*r-1)*(6*r*r-13*r+8)*f6/(4*(r-1)**2*(r+4)**2),'sextic on rational s')
need((18*r**3-31*r*r+14*r).subs(r,-4)!=0,'r=-4 exception')
N=z.Poly(ns[0],X)
# At C=0, the known residual has root X=s. Check the exact identity.
vcheck=z.cancel(N.as_expr().subs(X,s)/(r*(r-s)*C))
need(vcheck in [1,-1],'residual at s')
c2=z.cancel(N.coeff_monomial(X*X).subs(s,sv))
c1=z.cancel(N.coeff_monomial(X).subs(s,sv))
need(z.gcd(c2.as_numer_denom()[0],f6)==1 and z.gcd(c2.as_numer_denom()[1],f6)==1,'nonzero linear factor leader')
xv=z.cancel(-c1/c2-sv)
dx=z.cancel(D.subs(X,xv))
need(z.rem(dx.as_numer_denom()[0],f6,r)==0 and z.gcd(dx.as_numer_denom()[1],f6)==1,'sixth dirty forbidden root')
print('sextic guarded specialization: actual extra dirty would have zero fitted value PASS')
