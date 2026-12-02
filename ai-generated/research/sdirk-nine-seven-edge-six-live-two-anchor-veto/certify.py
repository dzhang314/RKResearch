"""Two complete good places, every orientation in the original finite fixed-clock set."""
from flint import nmod_poly as P,nmod_mat as M
from math import comb,factorial
from itertools import combinations
from hashlib import sha256
D=[9088,33280,-890624,87808,10756480,-23126432,18823840,-6588344,823543]
def place(p,q):
 X=P([0,1],p);T=(7*q+2)%p;iv=lambda a:pow(int(a)%p,-1,p)
 dd=P(D,p);assert dd.degree()==8 and dd(q)==0 and dd.derivative()(q)and T
 lag=lambda n:sum((comb(n,i)*(-1)**(n-i)*iv(factorial(i))*(X+1)**i for i in range(n+1)),P([],p))
 L=lag(4);G=X*X-2*X-1;rr=[L,G]
 lists=[]
 for f in rr:
  roots=sorted(int(x)for x,m in f.roots());assert len(roots)==f.degree()and f.gcd(f.derivative()).degree()==0;lists.append(roots)
 assert lag(3).gcd(L).degree()==0
 hw=lists[0]+[j*q%p for j in range(7)]+lists[1];assert len(set(hw+[7*q%p]))==14
 def moment(f):return sum(int(c)*iv((i+1)*T)*(pow(T-1,i+1,p)-(-1)**(i+1))for i,c in enumerate(f))%p
 rear=(14*q-2)%p;cert=[];marks=[]
 for a,b in combinations(hw,2):
  Z=(X-7*q)*(X-a)*(X-b);m=[moment(Z*X**j)for j in range(6)];H=M([[m[i+j]for j in range(3)]for i in range(3)],p);dt=int(H.det());assert dt
  F=Z*P(list(map(int,H.solve(M([[-m[i+3]]for i in range(3)],p)).entries()))+[1],p);J=F(P([rear,-1],p))
  assert F.degree()==J.degree()==6 and all(not moment(F*X**i)for i in range(3))
  g,u,v=F.xgcd(J);assert g.degree()==0;u*=iv(g[0]);v*=iv(g[0]);assert u*F+v*J==P([1],p)
  r=int(F.resultant(J));assert r;marks.append((a,b,dt,r));cert.append(tuple([int(e)for e in f]for f in (F,J,u,v)))
 assert len(cert)==78
 print('place',p,q,'q derivative',int(dd.derivative()(q)),'Laguerre and first-pair roots',lists,'78 S3 determinants/resultants SHA',sha256(repr(marks).encode()).hexdigest())
 return cert
if __name__=='__main__':place(1823,499);place(1847,1365)
