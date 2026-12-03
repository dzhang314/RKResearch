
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
assert s.degree(P,X)==1
h2=lambda u:2*h(u)
M=2*a*g-6*a-g+4
K5=(g-4)*(3-4*(a+b+z)+6*(a*b+a*z+b*z))-2*(5*g-18)*a*b*z
Pb=4*a*b*g-12*a*b-2*a*g+8*a-2*b*g+8*b+g-4
assert F(s.resultant(P.subs(X,z),K5,z)-6*(g-4)*h2(a)*h2(b)*Pb)==0
bb=(2*a-1)*(g-4)/(2*M)
p0=F(P.subs(b,bb))
assert F(p0-(X-1)*(g-4)**3*h2(a)**2/(2*M*M))==0
assert F(s.integrate(X*D(X),(X,0,1)))==0
assert F(s.integrate(X**2*D(X),(X,0,1))-D(1)*(10-g)/120)==0
assert F(s.integrate(D(X),(X,0,1))/D(0)-(g-6)/(6*(g-4)))==0
print('first-clean5 exact generic affine projection: passed',flush=True)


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


import sympy as s
from sympy.polys.fields import field
from sympy.polys.rings import ring
K,a,r=field('a,r',s.QQ)
P,X=ring('X',K.to_domain())
N=lambda c,d=1:K(c)/d
Z=K.zero;O=K.one
kr=2*(r-2)/(r-1)
b=r*(2*a-1)/(2*(a*(r+1)-r))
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
c=[Z,a,b,O,O,r]
d=[Z,D(a),D(b),D(1),Z,D(r)]
row1=[[],[a],[b-m1(b)/a,m1(b)/a],[1-u4-v4,u4,v4],pool(c[:4],ms(O,Z))]
m6=pool(c[:4],ms(r,D(r)))
k6=(sum((k*D(j) for k,j in zip(m6[1:],c[1:4])),Z)-la*(r-a)*D(r))/D(1)
row1.append(m6[:3]+[m6[3]-k6,k6])
def W(row,i,x=None):
    return dot(row,powv(c[:i],4))-(c[i] if x is None else x)**5/5
def Zmark(row,i,sig,x=None):
    return dot(row,[t*t*di for t,di in zip(c[:i],d[:i])])-sig*W(row,i,x)
for i in range(1,6):
 row=row1[i]
 assert [dot(row,powv(c[:i],j)) for j in range(4)]==ms(c[i],d[i])
 assert dot(row,d[:i])==la*(c[i]-a)*d[i]
 assert dot(row,[u*v for u,v in zip(c[:i],d[:i])])==T(c[i])*d[i]
W0=W(row1[4],4)
Z0=Zmark(row1[4],4,D.get((2,),Z))
S0=W0*D.get((2,),Z)+Z0
den=a*(r+1)-r
dr=2*a*a*r-4*a*a+3*a-r
assert W0==(10*a*a*r-10*a*a-4*a*r+6*a-r)/(120*den)
assert Z0==-a*a*(4*r-3)/(120*dr)
assert S0==-a*a*(r-1)/(24*den)
def Zpaid(row,i,x=None):
    return W0*dot(row,[t*t*di for t,di in zip(c[:i],d[:i])])-S0*W(row,i,x)
Zpoly=intp([(c[i],Zpaid(row1[i],i)/d[i]) for i in [1,2,3,5]])
def can7(dd):
    mm=ms(X,dd)
    B1=(X-1)*D
    old0=(dd*(T-la*(X-a))-sum((z*mm[i] for (i,),z in B1.items()),P.zero))/D.get((0,),Z)
    mm[0]-=old0
    pu=pool([a,b,O,r],mm)
    kp=(sum((k*D(j) for k,j in zip(pu,[a,b,O,r])),P.zero)-la*(X-a)*dd)/D(1)
    return [old0]+pu[:2]+[pu[2]-kp,kp,pu[3]]
raw=can7(D);cl=can7(P.zero)
assert Zpaid(raw,6,X)-Zpoly*D==a*a*(a-X)*(r-X)**2*(X-1)*(2*X*a*r+2*X*a-2*X*r-2*a*r+r)/(240*den*dr)
assert Zpaid(cl,6,X)==X**2*a*a*(r-X)*(X-1)**2*(r-1)/(120*den)
assert W(cl,6,X)(r)==r**3*(6*r*r-15*r+10)*W0
F4=W0*(X-1)*(X-r)*D-S0*X**4-W0*r*D.get((0,),Z)*card([Z,a,b,O,r],Z)
assert F4.get((4,),Z)==-a/(120*(2*a-1))
print('exact row7 gates and unrestricted raw8 leader: passed',flush=True)
