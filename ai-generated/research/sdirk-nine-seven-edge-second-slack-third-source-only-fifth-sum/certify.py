"""Original weighted two-fourth cardinal block, three zero scalar models, and Möbius fifth sum."""
from pathlib import Path
import importlib.util
f=Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-second-slack-third-dirty-fourth-excluded'/'certify.py';sp=importlib.util.spec_from_file_location('true_fourth_field',f);old=importlib.util.module_from_spec(sp);sp.loader.exec_module(old)
from math import comb,factorial
from hashlib import sha256
K,Q,Xq,P,add,mul,sc,ev,interp=old.K,old.Q,old.Xq,old.P,old.add,old.mul,old.sc,old.ev,old.interp
def exact():
 q=K(Xq);t=2*q;c=3*q;a=4*q;T=7*q+2;one=[K(1)];X=[K(),K(1)];base=mul([K(-1),K(-2),K(1)],[-t,K(1)])
 L=lambda n:[K(sum(old.fmpq(comb(n,j)*comb(j,k)*(-1)**(n-j),factorial(j))for j in range(k,n+1)))for k in range(n+1)]
 L3,L4=L(3),L(4);mu=lambda n,f:sum((v*sum((K(old.fmpq(comb(n,i)*comb(j,k)*(-1)**(n-i+j-k)*factorial(k),factorial(i+k+1)))*T**(i+k)for i in range(n+1)for k in range(j+1)),K())for j,v in enumerate(f)),K())
 la=mu(7,one);assert mu(3,L4)==la and mu(3,mul(X,L4))==a*la
 Z=mul([-c,K(1)],L3);m0,m1=mu(3,Z),mu(3,mul(X,Z));dl=a*m0-m1;iv=dl.iv();assert (dl*la)*(dl*la).iv()==1
 def profile(z):
  U=mul(base,[-z,K(1)]);w=mu(4,U)/la;r0=-mu(3,U)+w*mu(3,L3);r1=-mu(3,mul(X,U))+w*mu(3,mul(X,L3));j=(a*r0-r1)*iv;C=(r0-m0*j)/la;J=[-w-c*j,j]
  return add(add(U,mul(J,L3)),sc(L4,C))
 # All coefficients are affine in z, since U,w and both right hand sides are.
 for z in(0,1,2):
  k=profile(K(z));assert not any((mu(3,k),mu(3,mul(X,k)),mu(2,k)))
 D=interp(lambda z:mu(2,mul(X,profile(z))),1);Y=interp(lambda z:mu(2,mul(mul(X,X),profile(z))),1);assert len(D)==len(Y)==2;h=D[0]*Y[1]-D[1]*Y[0];assert h*h.iv()==1;return dl*la,D,Y,h
def run(verbose=True):
 M,D,Y,h=exact();out=[];sha=sha256()
 for f in([M],D,Y,[h]):
  for v in f:sha.update((str(v.v)+'\n').encode())
 if verbose:print('original two-marker determinant, affine D and Y and their determinant exact Q(q) digest',sha.hexdigest())
 for p,q in((191,138),(233,35)):
  def place(v):
   a=0
   for j,w in enumerate(v.v):n,d=int(w.p),int(w.q);assert d%p;a+=n*pow(d,-1,p)*pow(q,j,p)
   return a%p
  m,A,B,r=place(M),[place(d)for d in D],[place(y)for y in Y],place(h);assert m and r and (A[0]*B[1]-A[1]*B[0])%p==r;out.append((p,m,A,B,r))
  if verbose:print('complete place',p,q,'two-fourth block determinant',m,'affine D,Y',A,B,'nonzero homogeneous slope determinant',r)
 return out
if __name__=='__main__':run()
