"""Exact projected causal rank receipts and genuinely varying old null site."""
import sys
from math import comb
from pathlib import Path
from sympy import Matrix, Poly, QQ, Rational as Q, cancel, factor, symbols
from sympy.polys.fields import field

sys.path.insert(0,str(Path(__file__).resolve().parent.parent /
                      "dirk14-nine-old-latest-clean-restore"))
import core
from poly import ev, inter, read

X,a,s=symbols("X a s")
B2=(X-1)*(X-Q(2,3))
Phi=B2*(X-Q(1,3))
j=lambda p:Poly(p,X).integrate().as_expr()
m=lambda p:Poly(p,X).integrate().eval(1)
P=X**6-Q(5,2)*X**5+Q(200,91)*X**4-Q(145,182)*X**3+Q(320,3003)*X**2-Q(23,6006)*X
U=[Phi*(3*X-2),Phi*(3*X-2)**3,Phi*(1-3*(3*X-2)**2)]
R=Matrix([[m(Phi*X**(i+k)) for i in range(1,7)] for k in range(5)])
assert R.rank()==5 and R*Matrix([Poly(P,X).nth(k) for k in range(1,7)])==Matrix([0]*5)
assert all(m(j(P)*q)==0 for q in U)
assert m(B2*P)==Q(-3,112112)
print("unique monic projected scalar relation, exact compatibility, and strict final-slot discrepancy")

# The shifted-quotient identity, without dividing by the shifted clock.
d,D,n,ell,c,e,A,B=symbols("d D n ell c e A B")
E0=e
E1=d*e+n
E3=d*d*E1-ell
k=-ell*D/n
C=c*(d**3+A*d*d+B*d+k)
assert cancel(d*(E3+k*E0+(A*d+B)*E1)-(E1*C/c-ell*(d-D)))==0
print("first high row: proportionality forces V1=0 and either zero self or the fixed affine clock/height")

# For the generic old check, make the zero-th powers explicit for
# SymPy's rational-function field (which rejects 0**0).
def powers(x,j):
    return [t**j if j else 1 for t in x]


def head(q):
    o,i=q(0),q(1)
    c,h=list(map(q,core.C0)),list(map(q,core.H0))
    A=[list(map(q,row)) for row in core.A0]
    T=[[o],[o],[i]]
    R=[]
    for k in range(3,6):
        T.append(inter(c[1:k],[(read(w,powers(c,k))-y**(k+1)/(k+1))/v
                               for w,y,v in zip(A[1:k],c[1:k],h[1:k])]))
    for k in range(3):
        R.append(inter(c[1:k+3],[read(w,[t*y for t,y in zip(powers(c,k),h)])/v
                                 for w,v in zip(A[1:k+3],h[1:k+3])]))
    return c,h,A,T,R


def feat(c,h,d,m):
    return [[x**i if i else 1 for i in range(d+1)] +
            [y*(x**j if j else 1) for j in range(m+1)] for x,y in zip(c,h)]


core.head,core.feat=head,feat
F,A,Z=field("a,z",QQ)
q=lambda x:F(Q(x))
t=q(-1)
den=lambda x:(32*A*A-32*A+7)*x-16*A*A+15*A-3
h=lambda x:x*(x-A)*(3*x*x-2*(A+1)*x+A)/(6*den(x))
r,v=core.model([h(t),Z,h(Z)],t,A,q,bool,lambda _:0)
Qold=(4800*A**8*Z-2400*A**8-15360*A**7*Z**2+16520*A**7*Z-8070*A**7
      +29780*A**6*Z**2-46760*A**6*Z+20505*A**6-22498*A**5*Z**2+45900*A**5*Z
      -13198*A**5+10027*A**4*Z**2-30292*A**4*Z+1112*A**4-4010*A**3*Z**2
      +17166*A**3*Z+1736*A**3+1283*A**2*Z**2-6856*A**2*Z-609*A**2
      -174*A*Z**2+1458*A*Z+60*A-120*Z)
l=Z*(Z+1)*(2*Z-1)*(4*Z-3)*(4*Z-1)
assert not r[1] and not v[8]
assert r[2]==-l*(A-Z)*Qold/((3*A+5)*(170*A*A-165*A+36)*den(Z)**2)
assert r[0]==r[2]*l*(Z-1)*(5*A*A-5*A+1)/(72*(3*A-2)*(16*A-5)*den(Z))
zs=symbols("z")
assert cancel(Qold.as_expr().subs(symbols("a"),2)+4*(161740*zs*zs-361887*zs+182003))==0
print("moving old causal eighth and second derivative membership share one exact quadratic")

Pold=X*(X-1)*(X-a)
f0=j(Pold**2)
L1=(7*a*a-7*a+2)/210
La=a**5*(2*a*a-7*a+7)/210
assert cancel(f0.subs(X,1)-L1)==0 and cancel(f0.subs(X,a)-La)==0
J6=list(map(Q,("4/429","-24/143","150/143","-40/13","60/13","-24/7","1")))
m0=[sum(J6[j]*comb(j,k) for j in range(k,7))*(-1)**k/(k+1) for k in range(7)]
PJ=sum(c*(La-L1*a**(k+1))*s**k for k,c in enumerate(m0))
at={a:2,s:Q(1,3)}
assert PJ.subs(at)==0 and PJ.diff(s).subs(at)!=0
assert -PJ.diff(a).subs(at)/PJ.diff(s).subs(at)!=0
print("the old Jacobi scale is simple and genuinely moves with the old null clock")
