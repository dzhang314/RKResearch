"""Original nodal reductions at complete simple places: off2 cubic, both first donors."""
from flint import nmod_poly as P,nmod_mat as M
from itertools import product
from math import factorial,comb
from hashlib import sha256
D=[9088,33280,-890624,87808,10756480,-23126432,18823840,-6588344,823543]
def place(p,q):
 X=P([0,1],p);one=P([1],p);T=(7*q+2)%p;iv=lambda a:pow(int(a)%p,-1,p);s=(14*q-2)%p
 d=P(D,p);assert d.degree()==8 and not d(q)and d.derivative()(q) and T
 cubic=X**3-6*X**2+3*X+4
 quad=X**2-2*X-1
 def roots(f,n):
  r=sorted(int(a)for a,m in f.roots()if m==1)
  assert f.degree()==len(r)==n and f.gcd(f.derivative())==one
  return r
 zset=roots(cubic,3);ws=roots(quad,2)+[(j*q)%p for j in range(2,6)];sink=7*q%p
 assert len(set(zset+ws+[sink]))==10
 def moment(f):
  return sum(int(c)*iv((i+1)*T)*(pow(T-1,i+1,p)-(-1)**(i+1))for i,c in enumerate(f))%p
 ref=P([s,-1],p);cert=[];sext=[];quin=[]
 def fit(F,n):
  J=F(ref);assert F.degree()==J.degree()==n
  g,u,v=F.xgcd(J);assert g==one and u*F+v*J==one
  rr=int(F.resultant(J));assert rr
  cert.append(tuple([int(i) for i in f]for f in (F,J,u,v)))
  return rr
 for w,z in product(ws,zset):
  base=(X-sink)*(X-w)*(X-z);m=[moment(base*X**i)for i in range(6)]
  A=M([[m[i+j]for j in range(3)]for i in range(3)],p);dt=int(A.det());assert dt
  C=P([int(e) for e in A.solve(M([[-m[i+3]]for i in range(3)],p)).entries()]+[1],p)
  F=base*C;assert not any(moment(F*X**i)for i in range(3));sext.append((w,z,dt,fit(F,6)))
 x=(1+X)*iv(T)
 def leg(j):
  return sum(((-1)**(j-i)*comb(j,i)*comb(j+i,i)*x**i for i in range(j+1)),P([],p))
 L4,L5=leg(4),leg(5)
 def anchor(a):
  l=int(L4(a));assert l
  U=L5*l-L4*int(L5(a));assert U.degree()==5 and not U(a)
  return U
 V=anchor(sink);qt=[]
 for w in ws:
  v=int(V(w));assert v
  U=anchor(w);r=fit(U,5);quin.append((w,v,int(L4(w)),r));qt.append((int(V(w)),int(L4(w))))
 print('place',p,'q',q,'D derivative',int(d.derivative()(q)),'L3 roots',zset,'six heads',ws,'sink L4',int(L4(sink)))
 print('18 original sextic determinant/resultants',sha256(repr(sext).encode()).hexdigest(),'6 original quintic guards/resultants',sha256(repr(quin).encode()).hexdigest())
 return cert,qt
if __name__=='__main__':place(263,108);place(457,314)
