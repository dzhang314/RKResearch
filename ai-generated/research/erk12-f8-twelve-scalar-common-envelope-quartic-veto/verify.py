"""Exact true first-three cofactor read and the original two quartic residuals."""
from sympy import QQ, Rational as Q, Matrix, Poly, symbols, factor, resultant, integrate
from sympy.polys.fields import field
from math import prod

def gauss(K,M,b):
 Z=K.zero
 A=[list(x)+[y]for x,y in zip(M,b)];n=len(A)
 for i in range(n):
  j=next(j for j in range(i,n)if A[j][i]);A[i],A[j]=A[j],A[i]
  z=A[i][i];A[i]=[x/z for x in A[i]]
  for j in range(n):
   if i==j:continue
   r=A[j][i]
   if r:A[j]=[x-r*y for x,y in zip(A[j],A[i])]
 return [row[-1]for row in A]

def seed(K,s,u,A,t):
 o,z=K.one,K.zero
 x0=s*s/2+A
 E=lambda y:2*o/3+(y-o)/(s-o)*((x0-s**3/3)/A-2*o/3)
 F=lambda y:-(y-o)/(s-o)*x0/(2*A)
 G=lambda x: ((u**3/3-u*u/2+x*(E(u)-1))/(s*(s-1)))
 def check(x):
    b=G(x);a=u*u/2+x-s*b
    return -a/2+A*b-x*F(u)
 D=-check(z)/(check(o)-check(z))
 V=[o,s,u];H=[-o/2,A,D]
 def PP(j):return [x**j for x in V]
 Y=PP(1); Y2=PP(2);Y3=PP(3); YH=[x*y for x,y in zip(V,H)]
 L=[[],[x0],[u*u/2+D-s*G(D),G(D)]]
 dot=lambda a,b:sum((x*y for x,y in zip(a,b)),z)
 g=[(dot(R,Y3)-x**4/4)/h for R,x,h in zip(L,V,H)]
 h=[dot(R,YH)/h for R,h in zip(L,H)]
 def itr(q,x):
    return sum((p*prod(((x-y)/(yi-y)for j,y in enumerate(V)if j!=i),start=o)
        for i,(p,yi)in enumerate(zip(q,V))),z)
 bases=[PP(1),PP(2),H]
 d0=gauss(K,bases,[t*t/2,t**3/3,z])
 d1=gauss(K,bases,[o,E(t),F(t)])
 R=[(dot(d0,Y3)-t**4/4,dot(d1,Y3)-itr(g,t)),
    (dot(d0,YH),dot(d1,YH)-itr(h,t))]
 L0=R[0][0]*R[1][1]-R[1][0]*R[0][1]
 return L0,dict(R=R,H=H,L=L+[(d0,d1)],E=E,F=F,g=g,h=h,V=V)

def verify():
 K,s,u,A,t=field('s u A t',QQ)
 L,D=seed(K,s,u,A,t)
 S,U,A0,T,X=symbols('s u A t X')
 r=A0+S*S/2
 E=lambda y:Q(2,3)+(y-1)/(S-1)*((r-S**3/3)/A0-Q(2,3))
 F=lambda y:-(y-1)/(S-1)*r/(2*A0)
 b=(U**3/3-U*U/2+X*(E(U)-1))/(S*(S-1)); a=U*U/2+X-S*b
 G=factor(-a/2+A0*b-X*F(U))
 p=Poly(G.as_numer_denom()[0],X)
 assert p.degree()==1
 n,d=p.nth(0),p.nth(1)
 assert factor(resultant(n,d,A0)+48*S**6*U**5*(S-1)**4*(S-U)*(U-1)**2)==0
 assert factor(D['H'][2].as_expr()+n/d)==0
 num=-4*A0*U+6*A0+3*S*S-2*S*U
 assert factor(n+A0*U**2*(S-1)*num)==0
 M=Matrix([[1,S,U],[1,S*S,U*U],[-Q(1,2),A0,-n/d]])
 live=U*(2*A0+S)*(2*A0+S*S)**2*(S-U)*(U-1)/(2*d)
 assert factor(M.det()-live)==0
 print('true cubic affine pivot and original three-donor frame: all colliding or singular denominators covered')
 target=-T*T*(2*A0+S*S)*(S-T)*(T-1)*(T-U)**2/(4*num)
 assert factor(L.as_expr()-target)==0
 print('undivided two-quartic cross determinant has only actual collision and Euler boundary factors')
 assert factor(E(X).subs(A0,-S*S/2)-2*X/3)==0
 assert factor(F(X).subs(A0,-S*S/2))==0
 assert factor(F(X).subs(A0,-S/2)-(X-1)/2)==0
 assert [integrate(X*(X-1)*X**j,(X,0,1))for j in (1,2)]==[-Q(1,12),-Q(1,20)]
 print('both actual cubic degeneracies imply forbidden degree-one or degree-two cardinality moments')

if __name__=='__main__':
 verify()
