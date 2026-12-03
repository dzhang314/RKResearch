"""Uncancelled scalar identities for projected actual higher conditions."""
from sympy import Matrix, symbols, factor, Rational
A,B,m0,ep=symbols("A B m0 epsilon")
a,b,w,ell,k8,eps13,J=symbols("a b w ell K8 eps13 J")
def eq(x,y=0):
    assert factor(x-y)==0,(x,y)
tau=-B/(3*B-2*A)
d4v=m0*B**3*tau+m0*(B**2*A**3/(3*B-2*A)-B**4)/(5*(A-B))
eq(d4v,m0*B**2*(A-B)*(A+2*B)/(5*(3*B-2*A)))
err=-9*m0*B**2*(A-B)/(13*(3*B-2*A))
eq(d4v+13*(A+2*B)*err/45)
g8=ell/8-k8/9
q=-J/9-(a+w)*ep/9+ep*g8-13*(A+2*B)*ep/45-ep*(13*ell/40-Rational(13,9))-14*eps13/45
eq(q.subs({ell:k8+a,eps13:(-k8+b+1)*ep-J,A:1-a,B:1-b}),J/5+(-a+12*b+12-5*w)*ep/45)
print("exact raw fourth-adjoint product and uneliminated scalar mixed projection")
va,vb,na,nb,Y,pb,pw,l0,l1,z=symbols("va vb na nb Y pb pw l0 l1 z")
eq(Matrix([[va,0,l0],[vb,pb,l1],[0,pw,0]]).det().subs(vb,-na*va/nb),
   -pw*va*(na*l0+nb*l1)/nb)
X,h,e=symbols("X h e")
F=(X-h)*(X-e)*(X-z+a-w)
u=z-a+w
eq(F,X**3-(h+e+u)*X**2+(h*e+(h+e)*u)*X-h*e*u)
print("exact three-response determinant and actual mixed source expansion")
