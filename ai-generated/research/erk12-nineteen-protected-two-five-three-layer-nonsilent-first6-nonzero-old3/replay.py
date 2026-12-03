
import sympy as s
X,a,b,z,g=s.symbols('X a b z g')
R=s.Rational;F=s.factor
h=lambda x:g*(x-1)*(x-R(1,2))+3*x-2
D=lambda x:-a*a*h(x)/(2*h(a))
m1=lambda x:D(x)+s.sympify(x)**2/2
rhob=(a*m1(b)-b**3/3)/D(b)
rho=2*X/3+(rhob-2*b/3)*(X-a)/(b-a)
lam=-a*m1(b)/(2*(b-a)*D(b))
m2=lambda x:X**3/3+D(X)*rho
u=(b*m1(X)-m2(X))/(a*(b-a))
v=(m2(X)-a*m1(X))/(b*(b-a))
G4=F(u*D(a)+v*D(b)-lam*(X-a)*D(X))
P=F(s.fraction(G4)[0]/(a*(X-a)*(X-b)))

U=X*X*(g*X-g+4)
L=s.interpolate([(a,U.subs(X,a)/h(a)),(b,U.subs(X,b)/h(b))],X)
pv=F((U-h(X)*L)/((X-a)*(X-b)))
n,d=s.fraction(pv)

A1=4*a*b*g-12*a*b-2*a*g+8*a-2*b*g+8*b+g-4
B1=5*a*b*g*g-2*a*b*g-3*a*g*g+12*a*g-3*b*g*g+12*b*g+2*g*g-16*g+32
rational_a=(2*a-1)*(g-4)/(2*(2*a*g-6*a-g+4))
M=(5*g-2)*a-3*(g-4)
rational_b=(3*a*g*(g-4)-2*(g-4)**2)/(g*M)
assert F(P.subs(X,1)-A1*B1)==0
assert F(s.resultant(P,n,X)+(g-4)**2*(2*h(a))*(2*h(b))*B1)==0
assert F(P.subs(b,rational_b)-6*(X-1)*(g-4)**4*(2*h(a))**2/(g*M*M))==0
K5=(g-4)*(3-4*(a+b+1)+6*(a*b+a+b))-2*(5*g-18)*a*b
assert F(K5.subs(b,rational_a))==0
zc=s.symbols('u0')
La=2*(4*zc*zc*g**3-4*zc*zc*g*g-12*zc*zc*g-4*zc*g**3+14*zc*g*g+20*zc*g-48*zc+g**3-6*g*g+32)
Nu=(g-4)*(2*zc*g-g+4)*(2*zc*g-2*zc-g+4)
for orient in [{a:1,b:zc},{a:zc,b:1}]:
    assert F(P.subs(orient)-(La*X-Nu))==0
assert F(s.resultant(La,-Nu,zc)-192*g*(g-4)**7)==0
actual_u=(g-4)*(g+2)/(2*g*g)
assert F(La.subs(zc,actual_u)).subs(g,6)==0
assert F((Nu/La).subs(zc,actual_u)-(g-4)*(g-2)/((g-6)*(g+2)))==0
print('affine raw4 orientations, no missing leader, both matched factors, and primitive contact: passed',flush=True)

for ori in [0,1]:

 import sympy as s
 from sympy.polys.fields import field
 from sympy.polys.rings import ring
 K,u0,g=field('u0,g',s.QQ)
 P,X=ring('X',K.to_domain())
 N=lambda c,d=1:K(c)/d
 Z=K.zero;O=K.one
 kr=g
 a,b=(O,u0) if ori==0 else (u0,O)
 lead=2*(4*u0**2*g**3-4*u0**2*g**2-12*u0**2*g-4*u0*g**3+14*u0*g**2+20*u0*g-48*u0+g**3-6*g**2+32)
 z=(g-4)*(2*u0*g-g+4)*(2*u0*g-2*u0-g+4)/lead
 h=kr*(X-1)*(X-N(1,2))+3*X-2
 D=h*(-a*a/(2*h(a)))
 m1=X*X/2+D
 rhob=(a*m1(b)-b**3/3)/D(b)
 rho=2*X/3+(rhob-2*b/3)*(X-a)/(b-a)
 la=-a*m1(b)/(2*(b-a)*D(b))
 m2=X**3/3+rho*D
 u4=(b*m1(z)-m2(z))/(a*(b-a))
 v4=(m2(z)-a*m1(z))/(b*(b-a))
 def intp(points):
     out=P.zero
     for j,v in points:
        w=P.one
        for k,_ in points:
           if k!=j:w*= (X-k)/(j-k)
        out+=w*v
     return out
 B=intp([(a,a*a/2),(b,(a*a*m1(b)-b**4/4)/D(b)),(z,(u4*a**3+v4*b**3-z**4/4)/D(z))])
 T=intp([(a,Z),(b,m1(b)*D(a)/D(b)),(z,(u4*a*D(a)+v4*b*D(b))/D(z))])
 def card(nodes,n):
     out=P.one
     for j in nodes:
        if n!=j: out*= (X-j)/(n-j)
     return out
 def pool(nodes,mm):
     vals=[]
     for j in nodes:
       q0=card(nodes,j)
       vals.append(sum((co*mm[k] for (k,),co in q0.items()),P.zero if hasattr(mm[0],"ring") else Z))
     return vals
 def ms(w,d):
     rh,bh = (rho,B) if w is X else (rho(w),B(w))
     return [w,w*w/2+d,w**3/3+rh*d,w**4/4+bh*d]
 def dot(t,u):
     return sum((a*b for a,b in zip(t,u)),Z)
 def show(t):
     return s.factor(t.as_expr())
 def powv(c,j):return [x**j if j else O for x in c]

 m=ms(X,D)
 card0=card([Z,a,b,z],Z)
 alpha=sum((co*m[j] for (j,),co in card0.items()),P.zero)
 Ea=sum((v*m[j] for (j,),v in D.items()),P.zero)-D.get((0,),Z)*alpha-la*(X-a)*D
 Ec=sum((v*m[j] for (j,),v in (X*D).items()),P.zero)-T*D
 p=(X-a)*(X-b)*(X-z)
 E=Ea.exquo(p)
 F=Ec.exquo(p)
 e=[E.get((j,),Z) for j in [0,1]]
 f=[F.get((j,),Z) for j in [0,1]]

 ce=e[0]*f[1]-f[0]*e[1]
 Qa=2*g*u0*u0-3*g*u0+g+6*u0-4
 Qb=4*g**3*u0*u0-4*g**3*u0+g**3+2*g*g*u0*u0+5*g*g*u0-3*g*g-18*g*u0*u0+62*g*u0-24*g-72*u0+80
 den0=(2*g*u0-g+4)*(2*g*u0-g-2*u0+4)
 base=-(g-4)*(2*g*g*u0-g*g+2*g+8)*(lead/2)**2
 if ori==0:
     assert ce==base/(128*u0*den0*Qa*Qb)
 else:
     assert ce==u0**3*base/(32*den0*Qa**3*Qb)
 # identity after the earned u substitution, with no division by x.
 uv=(g-4)*(g+2)/(2*g*g)
 gu=s.Symbol('g')
 uu=s.Symbol('u0')
 xx=s.Symbol('X')
 fs=s.factor(show(F).subs(uu,show(uv)))
 lin=xx*(gu-6)*(gu+2)-(gu-4)*(gu-2)
 if ori==0:
     target=-gu**2*(gu-6)*(gu+2)*lin/(128*(gu**2-4*gu+36))
 else:
     target=gu*(gu-6)*(gu-4)*(gu+2)**3*lin/(2048*(gu**2-4*gu+36))
 assert s.factor(fs-target)==0
print('both distinct nonzero raw4 orientations: raw5 determinant and forced duplicate passed',flush=True)

for ori,k in [(i,k) for i in [0,1] for k in [0,1]]:

 import sympy as s
 from sympy.polys.fields import field
 from sympy.polys.rings import ring
 K,g=field('g',s.QQ)
 P,X=ring('X',K.to_domain())
 N=lambda c,d=1:K(c)/d
 Z=K.zero;O=K.one
 kr=g
 u0=(g-4)/(2*(g-k))
 a,b=(O,u0) if ori==0 else (u0,O)
 lead=2*(4*u0**2*g**3-4*u0**2*g**2-12*u0**2*g-4*u0*g**3+14*u0*g**2+20*u0*g-48*u0+g**3-6*g**2+32)
 z=Z
 h=kr*(X-1)*(X-N(1,2))+3*X-2
 D=h*(-a*a/(2*h(a)))
 m1=X*X/2+D
 rhob=(a*m1(b)-b**3/3)/D(b)
 rho=2*X/3+(rhob-2*b/3)*(X-a)/(b-a)
 la=-a*m1(b)/(2*(b-a)*D(b))
 m2=X**3/3+rho*D
 u4=(b*m1.get((0,),Z)-m2.get((0,),Z))/(a*(b-a))
 v4=(m2.get((0,),Z)-a*m1.get((0,),Z))/(b*(b-a))
 def intp(points):
     out=P.zero
     for j,v in points:
        w=P.one
        for k,_ in points:
           if k!=j:w*= (X-k)/(j-k)
        out+=w*v
     return out
 B=intp([(a,a*a/2),(b,(a*a*m1(b)-b**4/4)/D(b)),(z,(u4*a**3+v4*b**3-z**4/4)/D.get((0,),Z))])
 T=intp([(a,Z),(b,m1(b)*D(a)/D(b)),(z,(u4*a*D(a)+v4*b*D(b))/D.get((0,),Z))])
 def card(nodes,n):
     out=P.one
     for j in nodes:
        if n!=j: out*= (X-j)/(n-j)
     return out
 def pool(nodes,mm):
     vals=[]
     for j in nodes:
       q0=card(nodes,j)
       vals.append(sum((co*mm[k] for (k,),co in q0.items()),P.zero if hasattr(mm[0],"ring") else Z))
     return vals
 def ms(w,d):
     rh,bh = (rho,B) if w is X else (rho(w),B(w))
     return [w,w*w/2+d,w**3/3+rh*d,w**4/4+bh*d]
 def dot(t,u):
     return sum((a*b for a,b in zip(t,u)),Z)
 def show(t):
     return s.factor(t.as_expr())
 def powv(c,j):return [x**j if j else O for x in c]


 uv=(b*m1-m2)/(a*(b-a))
 vv=(m2-a*m1)/(b*(b-a))
 m=ms(X,D)
 Ea=m[3]-(a+b)*m[2]+a*b*m[1]
 Ec=uv*a*D(a)+vv*b*D(b)-T*D
 p=X*(X-a)*(X-b)
 E=Ea.exquo(p)
 F=Ec.exquo(p)
 e=[E.get((j,),Z) for j in [0,1]]
 f=[F.get((j,),Z) for j in [0,1]]

 if k:
     assert la==0
 elif ori==0:
     assert e[0]*f[1]-f[0]*e[1]==-g*(g-4)/48
 else:
     assert e[0]*f[1]-f[0]*e[1]==-(g-4)**2/96
print('actual raw4 at zero: both stationary and both nonzero determinant alternatives passed',flush=True)


import sympy as s
from sympy.polys.fields import field
from sympy.polys.rings import ring
K,a,g=field('a,g',s.QQ)
P,X=ring('X',K.to_domain())
N=lambda c,d=1:K(c)/d
Z=K.zero;O=K.one
kr=g
b=(3*a*g*(g-4)-2*(g-4)**2)/(g*((5*g-2)*a-3*(g-4)))
h=kr*(X-1)*(X-N(1,2))+3*X-2
D=h*(-a*a/(2*h(a)))
m1=X*X/2+D
rhob=(a*m1(b)-b**3/3)/D(b)
rho=2*X/3+(rhob-2*b/3)*(X-a)/(b-a)
la=-a*m1(b)/(2*(b-a)*D(b))
m2=X**3/3+rho*D
u4=(b*m1(1)-m2(1))/(a*(b-a))
v4=(m2(1)-a*m1(1))/(b*(b-a))
def intp(points):
    out=P.zero
    for j,v in points:
       w=P.one
       for k,_ in points:
          if k!=j:w*= (X-k)/(j-k)
       out+=w*v
    return out
B=intp([(a,a*a/2),(b,(a*a*m1(b)-b**4/4)/D(b)),(O,(u4*a**3+v4*b**3-N(1,4))/D(1))])
T=intp([(a,Z),(b,m1(b)*D(a)/D(b)),(O,(u4*a*D(a)+v4*b*D(b))/D(1))])
def card(nodes,n):
    out=P.one
    for j in nodes:
       if n!=j: out*= (X-j)/(n-j)
    return out
def pool(nodes,mm):
    vals=[]
    for j in nodes:
      q0=card(nodes,j)
      vals.append(sum((co*mm[k] for (k,),co in q0.items()),P.zero if hasattr(mm[0],"ring") else Z))
    return vals
def ms(w,d):
    rh,bh = (rho,B) if w is X else (rho(w),B(w))
    return [w,w*w/2+d,w**3/3+rh*d,w**4/4+bh*d]
def dot(t,u):
    return sum((a*b for a,b in zip(t,u)),Z)
def show(t):
    return s.factor(t.as_expr())
def powv(c,j):return [x**j if j else O for x in c]

m=ms(X,D)
card0=card([Z,a,b,O],Z)
alpha=sum((coef*m[j] for (j,),coef in card0.items()),P.zero)
Ea=sum((v*m[j] for (j,),v in D.items()),P.zero)-D.get((0,),Z)*alpha-la*(X-a)*D
Ec=sum((v*m[j] for (j,),v in (X*D).items()),P.zero)-T*D
p=(X-a)*(X-b)*(X-1)
E=Ea.exquo(p)
F=Ec.exquo(p)
e=[E.get((j,),Z) for j in [0,1]]
f=[F.get((j,),Z) for j in [0,1]]

assert F==-a*a*g*(X-1)*(5*a*g-2*a-3*g+12)/(4*(2*h(a))**2)
print('middle repeat second factor: exact ACd quotient forces a duplicate',flush=True)

import sympy as s
from sympy.polys.fields import field
from sympy.polys.rings import ring
K,a,g=field('a,g',s.QQ)
P,X=ring('X',K.to_domain())
N=lambda c,d=1:K(c)/d
Z=K.zero;O=K.one
kr=g
M=2*a*g-6*a-g+4
b=(2*a-1)*(g-4)/(2*M)
h=kr*(X-1)*(X-N(1,2))+3*X-2
D=h*(-a*a/(2*h(a)))
m1=X*X/2+D
rhob=(a*m1(b)-b**3/3)/D(b)
rho=2*X/3+(rhob-2*b/3)*(X-a)/(b-a)
la=-a*m1(b)/(2*(b-a)*D(b))
m2=X**3/3+rho*D
u4=(b*m1(1)-m2(1))/(a*(b-a))
v4=(m2(1)-a*m1(1))/(b*(b-a))
def intp(points):
    out=P.zero
    for j,v in points:
       w=P.one
       for k,_ in points:
          if k!=j:w*= (X-k)/(j-k)
       out+=w*v
    return out
B=intp([(a,a*a/2),(b,(a*a*m1(b)-b**4/4)/D(b)),(O,(u4*a**3+v4*b**3-N(1,4))/D(1))])
T=intp([(a,Z),(b,m1(b)*D(a)/D(b)),(O,(u4*a*D(a)+v4*b*D(b))/D(1))])
def card(nodes,n):
    out=P.one
    for j in nodes:
       if n!=j: out*= (X-j)/(n-j)
    return out
def pool(nodes,mm):
    vals=[]
    for j in nodes:
      q0=card(nodes,j)
      vals.append(sum((co*mm[k] for (k,),co in q0.items()),P.zero if hasattr(mm[0],"ring") else Z))
    return vals
def ms(w,d):
    rh,bh = (rho,B) if w is X else (rho(w),B(w))
    return [w,w*w/2+d,w**3/3+rh*d,w**4/4+bh*d]
def dot(t,u):
    return sum((a*b for a,b in zip(t,u)),Z)
def show(t):
    return s.factor(t.as_expr())
def powv(c,j):return [x**j if j else O for x in c]
def jpol(p):
    return P.from_dict({(k+1,):v/(k+1) for (k,),v in p.items()})
k=jpol(X*D)/D(1)
ar0=(jpol(D)-k*D(1))/D.get((0,),Z)
H=(X-a)*(X-b)*(X-1)
assert jpol(H)-ar0*H.get((0,),Z)==-X**2*(X-1)**2*2*h(a)/(4*M)
m=list(ms(X,D))
alp0=X-(m[3]-(a+b+1)*m[2]+(a*b+a+b)*m[1])/(a*b)
g6=sum((v*m[i] for (i,),v in ((X-1)*D).items()),P.zero)+D.get((0,),Z)*alp0-D*(T-la*(X-a))
assert g6==a*(a-X)*(X-1)*((g-2)*X-g+4)*((4*a*g-12*a-2*g+8)*X-2*a*g+8*a+g-4)/(32*(2*a-1)*h(a))
print('raw6 and clean6 exact primitive gates: passed',flush=True)
