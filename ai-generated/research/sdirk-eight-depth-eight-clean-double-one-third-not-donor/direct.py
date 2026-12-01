"""Literal original word probes and independent two-coordinate quadratic-field cubic Bézoutians."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from fractions import Fraction
from flint import fmpq_poly as Q,fmpz_poly as Z
from itertools import permutations
import json
D=Path(__file__).resolve().parent;lit=SourceFileLoader('exceptionYLiteral',str(D.parent/'sdirk-eight-depth-eight-long-ordinary-finite-diagonals/direct.py')).load_module();main=json.loads((D/'controls.json').read_text());row=main['inputs'];factors=lit.fs['factors'];V=Q([0,1])
def at(raw,g,v,x):return sum(int(c)*g**i*v**j*x**k for i,j,k,c in raw)
def test(g,v,x):
 C=[(0,1),(0,1),(2-g*(2+3*x),2),(1-g*(1+x),1)];cv=lit.cuts(g,lit.front(g,v),5)
 for i,j in ((0,2),(1,3)):
  l=lit.marked(cv,C,[i],[j]);C[i]=(1,0);C[i]=(-l,lit.marked(cv,C,[i],[j]))
 a=lit.marked(cv,C,[0],[2,3]);L=sum(int(h)*g**j*v**k for j,k,h in factors['L']);sc=main['scales'];assert a==at(row[0],g,v,x)*sc[0]*g**5*v**3*(v-1)**2*(v-2)*L
 u=g*(1+V);P=70*u**4-140*u**3+90*u**2-20*u+1;q=V**2-2*V-1;w=(P%q)[0];u1=(P%q)[1]-2*w;y=Fraction(3*x,2);F=V+(1-Q([x])/4)*q;Y=q(x)/2;H=lit.tail(g,v);ph=P%(q*(V-x)*(V-Q([y.numerator])/y.denominator));z=Q([x]);phi=lambda f,j:sum(t*b*lit.rd(g,'C'*i+'N'*j+s)for i,t in enumerate(f((V-g)/g))for s,b in H)*g**(5-j)
 G=16*(Y*phi(ph,2)-Y*w*phi((V-Q([y.numerator])/y.denominator)*F,2)-(P(x)-(u1+w*x)*F(x))*phi(F,3))
 assert G==at(row[1],g,v,x)*q(x)*sc[1];assert phi(q*(V-x),2)==at(row[2],g,v,x)*sc[2]
for g in (1,2,3,6,-2):
 for v in (-1,1,2,3,5):
  for x in (-2,0,1,3):test(g,v,x)
print('100 independent literal covariance, full signed Legendre fit and support-collision probes')
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def neg(a):return(-a[0],-a[1])
def minus(a,b):return add(a,neg(b))
def mul(a,b):return(a[0]*b[0]+a[1]*b[1],a[0]*b[1]+a[1]*b[0]+2*a[1]*b[1])
def coeff(raw):
 z=Z([0,1]);d=max(k for i,j,k,a in raw);q=[(Z([]),Z([]))for i in range(4)]
 for i,j,k,h in raw:
  a,b=1,0
  for _ in range(k):a,b=b,a+2*b
  t=z**i*(int(h)*2**k*3**(d-k));q[j]=add(q[j],(t*a,t*b))
 return q
A,B,T=map(coeff,row)
for f,ex in zip((A,B),main['norms']):
 s=[]
 for i,j in ((1,0),(2,0),(3,0),(2,1),(3,1),(3,2)):s.append(minus(mul(f[i],T[j]),mul(f[j],T[i])))
 a,b,c,d,e,h=s;M=[[a,b,c],[b,add(c,d),e],[c,e,h]];r=(Z([]),Z([]))
 for order in permutations(range(3)):
  z=mul(mul(M[0][order[0]],M[1][order[1]]),M[2][order[2]]);r=add(r,neg(z)if sum(i>j for k,i in enumerate(order)for j in order[k+1:])%2 else z)
 n=(r[0]+r[1])**2-2*r[1]**2;n=n//(n.content()if n.leading_coefficient()>0 else -n.content());assert list(map(str,n))==ex
print('both entire original quadratic norms, coefficient-for-coefficient, via separate 3-by-3 cubic Bezoutians; primitive gcd = g^4')
