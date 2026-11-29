from fractions import Fraction as F
from math import factorial
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def poly(roots):
    p=[F(1)]
    for c in roots:
        q=[F(0)]*(len(p)+1)
        for j,x in enumerate(p):q[j]-=c*x;q[j+1]+=x
        p=q
    return p
def ev(p,x):
    v=F(0)
    for q in p[::-1]: v=v*x+q
    return v
def lagrange(xs,j):
    p=poly([x for i,x in enumerate(xs)if i!=j])
    d=ev(p,xs[j])
    return [q/d for q in p]
def mean(i):return F(factorial(i),factorial(i+3))
def catalog(n):
 T=[()];S=[1];cap=[1]
 def part(r,j=0):
  if r==0:yield ();return
  for i in range(j,len(S)):
   if S[i]>r:break
   for f in part(r-S[i],i):yield (i,)+f
 for s in range(2,n+1):
  t=list(part(s-1));T+=t;S+=[s]*len(t);cap.append(len(T))
 return T,S,cap
def weights(nodes):
 w={x:sum(v*mean(i)for i,v in enumerate(lagrange(nodes,j)))for j,x in enumerate(nodes)}
 assert all(sum(w[x]*x**i for x in nodes)==mean(i)for i in range(9))
 return w
def pressure(raw,w):
 A,B,C,D,xi=raw
 a,b=1-A,1-B;QA=w[A]*a**3/20;QB=w[B]*(a*b*b/4-b**3/5)
 p=poly([0,xi,C,D]);z=QA*ev(p,A);y=QB*ev(p,B)
 if z+y==0:return
 tau=(A*z+B*y)/(z+y);return tau,poly([0,xi,C,D,tau])
def numeric(th,xi,p):
 v=th*(12*th**2-45*th+40)/(15*(th-2)**2);lam=v**3*(3*v**2-15*v+20)/16
 return ev(p,xi*v/th)-lam*ev(p,2*xi/th)
def symbolic(xi,ps):
 import sympy as sy
 w=sy.symbols('w');X=sy.Rational(xi);N=12*w*w-45*w+40;D=15*(w-2)**2;vN=w*N;vD=D
 # clear D^5 * w^5; minus scalar numerator vN^3/D^5 * poly(vN,D)
 first=sum(sy.Rational(f)*X**i*N**i*D**(5-i)*w**5 for i,f in enumerate(ps))
 second=vN**3*(3*vN**2-15*vN*D+20*D**2)*sum(sy.Rational(f)*(2*X)**i*w**(5-i)for i,f in enumerate(ps))/16
 expr=sy.Poly(first-second,w).clear_denoms()[1].primitive()[1]
 return expr.factor_list()[1]
def sets():
 return [list(map(F,a))for a in [('1/3','1/6','2','2/3','2/11'),('1/3','1/6','1/10','37/42','67/110')]]
