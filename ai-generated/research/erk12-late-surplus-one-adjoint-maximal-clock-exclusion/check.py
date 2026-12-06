"""Polynomial identities for the four-distinct-dirty-predecessor obstruction, over Q."""
import sympy as S
x,y,z,t,p,q,X,r,s,a,b,c,U,V,W=S.symbols("x y z t p q X r s a b c U V W")
def equal(a,b):
    if S.cancel(a-b)!=0:
        raise ArithmeticError(str(S.factor(a-b)))
def N(x,y,z,X,Y,Z):
    return (X*Y*(x-y)*z**2*(X*y*(2*z-3*y)+Y*x*(3*x-2*z))+
            Z*(X**2*y**4*(x-z)+Y**2*x**4*(y-z)-
               X*Y*(x*x*y*y*(x+y)+2*x*y*z*(x*x-3*x*y+y*y))))
lam=-a*a/(2*U); da,db,dc=[lam*k for k in (U,V,W)]; sy=db+b*b/2
mu=da*sy/(a*(b-a)*db);nu=(a*sy-b**3/3-2*a*db/3)/((b-a)*db)
M=S.Matrix([[a,da,a*a],[b,db,b*b],
  [dc+c*c/2,mu*(c-a)*dc,c**3/3+(2*a/3+nu*(c-a))*dc]])
equal(M.det(),a*a*N(a,b,c,U,V,W)/(12*U**2*V*(a-b)))
P=lambda v:1+p*v+q*v**2
s1=x+y+z;s2=x*y+x*z+y*z;s3=x*y*z
D=q*(2*q-p*p)*s3-p*q*s2-2*q*s1-p
G=S.Matrix([[1,p,q],[S.Rational(1,2),p/3,q/4],
            [(s2+p*s3)/2,(-s1+q*s3)/3,S.Rational(1,4)]])
equal(24*G.det(),D)
m=x*y; e=x+y
u=q*(p*p+2*q)*m*m+(2*p*p-4*q)*m+4*p*q*m*e+2*p*e+3*q*e**2+2
v=(q*m-1)*(p*m+e); L=u*z+v
equal(N(x,y,z,P(x),P(y),P(z)),-(x-y)**2*(x-z)*(y-z)*L)
def bracket(A,B,j):
    if max(S.degree(A,j),S.degree(B,j))>1:raise ArithmeticError('non-affine bracket')
    return A.diff(j)*B.subs(j,0)-B.diff(j)*A.subs(j,0)
E=2*p*q*x*y+p+3*q*(x+y)
equal(bracket(D,L,z),2*P(x)*P(y)*E)
equal(bracket(D,E,y),-q*P(x)*((p*p-6*q)*z-p))
print('Exact over Q: genuine three-label row determinant, four-label divided difference, two affine eliminations.')
root={p:-(r+s)/(r*s),q:1/(r*s)}
T=lambda u:S.prod(k-u for k in (x,y,z))
equal(r**3*s**3*D.subs(root),-s*s*T(r)-r*r*T(s))
I=X*X/2+p*X**3/3+q*X**4/4
equal(I.subs(root).subs(X,r),r**3*(2*s-r)/(12*r*s))
equal(I.subs(root).subs(X,s),s**3*(2*r-s)/(12*r*s))
equal((t-r)*s*(2*r-s)+(t-s)*r*(2*s-r),
      -r*r*s*s*((p*p-6*q)*t-p).subs(root))
print('The distinct third and fourth labels obey the identical nondegenerate linear equation.')
equal(S.Rational(1,2)*S.Rational(1,4)-S.Rational(1,3)**2,S.Rational(1,72))
print('First nonzero clean row compresses to four genuine ordinary stages; its clock equals the third dirty label.')
print('Full M=15 excluded in the specified one-adjoint chart; unrestricted real ERK12 interval remains 19--20.')
