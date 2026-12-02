"""Characteristic-zero computations in the original irreducible diagonal field, including both compact elimination alternatives."""
from pathlib import Path
import importlib.util,sys
R=Path(__file__).resolve().parent.parent
f=R/'sdirk-nine-seven-edge-second-slack-third-dirty-fourth-excluded'/'certify.py'
sp=importlib.util.spec_from_file_location('s9basis',f);basis=importlib.util.module_from_spec(sp);sp.loader.exec_module(basis)
K=basis.K;add=basis.add;mul=basis.mul;div=basis.div;gcd=basis.gcd;ev=basis.ev;sc=basis.sc;interp=basis.interp
from math import factorial,comb
from flint import fmpq
one=[K(1)];q=K(basis.Xq);T=7*q+2;c=3*q;I=7*q
def mu(n,F):
 def m(n,j):
  return sum((K(fmpq(comb(n,i)*comb(j,k)*(-1)**(n-i+j-k)*factorial(k),factorial(i+k+1)))*T**(i+k)for i in range(n+1)for k in range(j+1)),K())
 return sum((v*m(n,j)for j,v in enumerate(F)),K())
L=[K(fmpq(j,6))for j in (4,3,-6,1)]
G=[K(-1),K(-2),K(1)];M=mul([-I,K(1)],sc(L,K(6)))
def linear(x):return [-x,K(1)]
a=mu(3,[K()]+mul(linear(c),L))/mu(3,mul(linear(c),L));lam=mu(7,one);V=mu(3,[K()]+L)-a*mu(3,L)
def co(fn):
 return [fn(G),fn([K()]+G),fn([K(),K()]+G)] # in ascending powers of X multiply G
d=co(lambda U:lam*mu(3,mul(linear(a),U))-V*mu(4,U))
h=co(lambda U:lam*ev(U,c)-ev(L,c)*mu(4,U))
def rows(p): # evaluate in x,y: k2−(x+y) k1+xy k0
 return [[p[2],-p[1]],[-p[1],p[0]]]
A,B=rows(d);C,E=rows(h)
def pmul(z,i):
 h=one
 for _ in range(i):h=mul(h,z)
 return h
sv=add(mul(A,E),sc(mul(B,C),K(-1)));rr=[]
for j,t in enumerate(M):
 rr=add(rr,sc(mul(pmul(sc(A,K(-1)),j),pmul(B,4-j)),t))
def hank(z):
 f=mul(linear(a),linear(z));m=[mu(2,[K()]*i+f)for i in range(5)]
 b,k,g,h,j=m;return b*(g*j-h*h)-k*(k*j-h*g)+g*(k*h-g*g)
H=interp(hank,3)
def run(pr=True):
 assert len(M)==5 and len(rr)==5 and len(sv)==3 and len(H)==4
 assert gcd(M,H)==gcd(M,rr)==gcd(M,sv)==one
 for val in (a-c,ev(H,c),ev(L,c),ev(L,I),ev(G,c),ev(G,I),V,lam):assert val*val.iv()==1
 if pr:print('original K=Q(q): quartic anchor, quartic homogeneous two-anchor norm, quadratic one-anchor/singleton determinant; gcds of all three residuals (including Hankel) with the anchor are one; H(c) is a unit')
 out=[]
 for p,Q in ((191,138),(233,35)):
  from flint import nmod_poly as P
  def place(t):return sum(int(j.p)*pow(int(j.q),-1,p)*pow(Q,i,p)for i,j in enumerate(t.v))%p
  diag=P(basis.D,p);assert diag.degree()==8 and diag(Q)==0 and diag.derivative()(Q)!=0
  fs=[P([place(v)for v in pp],p)for pp in (M,H,rr,sv)]
  assert [v.degree()for v in fs]==[4,3,4,2]
  rows=[]
  for v in fs[1:]:
   g,t,r=fs[0].xgcd(v);assert g.is_one() and t*fs[0]+r*v==g
   rows.append([list(map(int,z))for z in (fs[0],v,t,r)])
  hc=int(fs[1](place(c)));assert hc
  if pr:print('complete arithmetic check',p,Q,'M,H,two-anchor norm,one/c determinant',[list(map(int,f))for f in fs],'H(c)',hc)
  out.append((p,rows,place(c),hc))
 return out
if __name__=='__main__':run()
