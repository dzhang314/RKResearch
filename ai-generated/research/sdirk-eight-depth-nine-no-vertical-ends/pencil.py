"""Complete three paid pencils, in adapted one-vertical and two-vertical bases."""
from flint import fmpz_mpoly_ctx as MC,fmpz_poly as Z
from math import factorial
from itertools import product
T=MC.get(('g','v','a'));g,v,a=T.gens();B=MC.get(('g','v'));gg,bv=B.gens();X=Z([0,1])
def head(g,u):return [2*g*g*u*u*(u-1),-2*g*u*(2*u-1)*(u-2),2*(u-1)**2*(u-2)]
def N(z,g):return [(-g*(z[j]if j<len(z)else 0)+(z[j-1]if j else 0))for j in range(len(z)+1)]
def C(z):return [0]+[j*z[j-1]for j in range(1,len(z)+1)]
def mark(z,h):return [a-(z[j]*h if j<len(z)else 0)for j,a in enumerate(C(z))]
def P3(g,u):
 z=[1]
 for h in [g,g*(1+u),g*(1+2*u)]:z=mark(z,h)
 return z
def pairs(g,u,h=None):
 Z=head(g,u);return [N(Z,g),P3(g,u) if h is None else mark(Z,h)]
def integral(x,y):return sum(a*b*(40320//factorial(i+j+1))for i,a in enumerate(x)for j,b in enumerate(y))
def build(g,u,v,a=None):
 E=pairs(g,u);O=pairs(g,v,a)
 def mat(j):return [[integral(x if j=='I'else N(x,g)if j=='N'else C(x),y) for x in E]for y in O]
 b,k,t=[mat(q)for q in 'ICN']
 D=lambda m:m[0][0]*m[1][1]-m[0][1]*m[1][0]
 S=lambda b,t:b[0][0]*t[1][1]+t[0][0]*b[1][1]-b[0][1]*t[1][0]-t[0][1]*b[1][0]
 return [D(t),S(b,t),S(k,t)],(b,k,t)
def un(f):return Z([f.to_dict().get((i,0),0)for i in range(f.degrees()[0]+1)])
def rb(f):return B.from_dict({(i,j):a for (i,j,k),a in f.to_dict().items() if not k})
def pp(f):return (f if f.leading_coefficient()>0 else -f)//f.content()
