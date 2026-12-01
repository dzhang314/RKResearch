"""Independently interpolate complete original projections using rooted tree words; interpolate physical taps by unit perturbations."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from functools import lru_cache,reduce
from flint import fmpz_poly as Z,nmod_poly as F
from math import factorial,prod
from itertools import permutations,combinations
import json,hashlib
R=Path(__file__).resolve().parent
B=SourceFileLoader('literalDepth',str(R.parent/'sdirk-eight-depth-eight-double-first-nonzero-second/direct.py')).load_module();X=Z([0,1])
def sha(f):return B.sha(B.prim(f))
@lru_cache(None)
def readInt(g,s):return B.rawread(g,s)
def read(g,s):return readInt(g,s) if isinstance(g,int) else B.rawread(g,s)
def basis(g,u,atStart,a):
 z=B.tail(g,u,not atStart)
 A=[(k+'N' if atStart else 'N'+k,q)for k,q in z]
 if a is not None:assert not atStart;return [A,[(w+k,s*q)for k,q in z for w,s in [('I',1-a),('C',-1)]]]
 # Expand actual unnormalized stage polynomial in physical C, reflecting the opposite signed clock.
 p=[1]
 for c in [g,g*(1+u),g*(1+2*u)]:
  h,k=(-c,1) if atStart else (1-c,-1);p=[(h*p[i]if i<len(p)else 0)+(k*p[i-1]if i else 0)for i in range(len(p)+1)]
 return [A,[('C'*j,q)for j,q in enumerate(p)]]
def mats(g,u,v,a):
 E=basis(g,u,True,None);O=basis(g,v,False,a)
 def scalar(x,y,w):return sum(a*b*read(g,r+w+s)for r,a in x for s,b in y)
 return [[[scalar(x,y,w)for x in E]for y in O]for w in ['', 'C', 'N']]
def coeff(g,u,v,a):
 BB,K,T=mats(g,u,v,a);det=lambda A:A[0][0]*A[1][1]-A[1][0]*A[0][1]
 plus=lambda a,b:[[t+z for t,z in zip(x,y)]for x,y in zip(a,b)]
 return [det(T),det(plus(BB,T))-det(BB)-det(T),det(plus(K,T))-det(K)-det(T)]
def at(y,u):
 F0=coeff(y,u,X,0);F1=coeff(y,u,X,1);H=[];pay=y**(2*u+2)*X**3*(X-1)**2*(X-2)
 for i,j in [(0,1),(0,2),(1,2)]:
  v,z=divmod(F1[i]*F0[j]-F0[i]*F1[j],pay);assert z.is_zero() and v.degree()==6;H.append(v)
 return [H[i].resultant(H[j])for i,j in [(0,1),(0,2),(1,2)]]
def det(A,p):
 n=len(A);return sum((-1)**sum(x>y for j,x in enumerate(s)for y in s[j+1:])*prod(A[i][j]for i,j in enumerate(s))for s in permutations(range(n)))%p
def physical(rec):
 p,g,u,v,a=[rec[s]for s in ['p','g','u','v','a']];iv=lambda x:pow(int(x)%p,-1,p)
 # Independently obtain the regular end as the input experiment for the middle matrix.
 B,K,T=[[[int(y)%p for y in x]for x in z]for z in mats(g,u,v,a)]
 e=T[1][0]*iv(T[0][0])%p;o=T[0][1]*iv(T[0][0])%p
 x4= (1-(K[0][1]*T[0][0]-T[0][1]*K[0][0])*iv(B[0][1]*T[0][0]-T[0][1]*B[0][0]))%p
 x5= (1-(K[1][0]*T[0][0]-T[1][0]*K[0][0])*iv(B[1][0]*T[0][0]-T[1][0]*B[0][0]))%p
 h0=g*v%p;half=iv(2);beta=(1+2*v-v*v)%p;s=3*v-2;k=4*v-beta*(2-v);n21=2*h0*s*iv(k)%p
 cl=[g,(g+h0)%p,(g+2*h0)%p];nn=[[],[h0],[(2*h0-n21)%p,n21]]
 def words(C,N):
  def n(z):return [sum(x*y for x,y in zip(r,z))%p for r in N]
  def aa(z):return [(a+g*b)%p for a,b in zip(n(z),z)]
  def cc(z):return [a*b%p for a,b in zip(C,z)]
  def rr(z):return [(x-y-w)%p for x,y,w in zip(cc(aa(z)),aa(cc(z)),aa(aa(z)))]
  def h(z):return [(x-g*y)%p for x,y in zip(cc(z),z)]
  z=[1]*len(C);de=[(x-y*half)%p for x,y in zip(aa(C),cc(C))]
  he=[(2*s*(x-(g+h0)*y)-2*k*t)%p for x,y,t in zip(cc(n(z)),n(z),n(n(z)))]
  return n,aa,cc,rr,h,de,he
 for c in [a,x4]:
  j=len(nn);cl.append(c);C=cl
  def eq(taps):
   n,A,clock,rr,h,d,H=words(C,nn+[taps]);z=[1]*len(C)
   ans=[n(z)[-1]-h(z)[-1],2*n(h(h(z)))[-1]-n(n(h(z)))[-1]-h(n(h(z)))[-1],h(d)[-1]-beta*n(d)[-1]]
   if j==4:ans.append((c-a)*H[-1]-e*n(H)[-1])
   return [x%p for x in ans]
  h=eq([0]*j);M=list(zip(*[[(x-y)%p for x,y in zip(eq([int(i==k)for i in range(j)]),h)]for k in range(j)]));de=det(M,p);assert de
  ns=[det([list(row[:k])+[-h[i]]+list(row[k+1:])for i,row in enumerate(M)],p)*iv(de)%p for k in range(j)];assert not any(eq(ns)) and ns[-1];nn.append(ns)
 assert nn==rec['weights'];n,A,C,rr,h,d,H=words(cl,nn);z=[1]*5
 M=[rr(w)for w in [z,cl,C(cl),n(n(z))]];sq=[q*q%p for q in d];assert det(M+[sq],p) and not det(M+[[1-20*c+90*c*c-140*c**3+70*c**4 for c in cl]],p)
 late=[g*(2 if u==1 else 1),1-x5,1-x4,1-a,1-g*(1+2*v),1-g*(1+v),1-g]
 # Exact elementary-symmetric integral, deliberately not using poly.integral.
 target=sum((-1)**len(s)*prod(s)*(factorial(8)//(8-len(s)))for j in range(8)for s in combinations(late,j))%p
 assert target==factorial(8)*rec['nodal']%p and target
 assert cl[-1]==rec['c4'] and x5==rec['c5']
 print('literal physical',p,g,'separating 5x5 determinant',det(M+[sq],p),'zero Legendre control, scaled ordinary seven-site integral',target)
def main():
 data=json.loads((R/'controls.json').read_text())
 for z in data:
  u=z['u']
  if z['kind']=='both':
   fs=coeff(X,u,z['v'],None);assert list(map(sha,fs))==z['original'] and B.prim(reduce(lambda a,b:a.gcd(b),fs))==X**z['power']
   print('doubly vertical literal original raw pencils',u,z['v'],'all three coefficients match')
  else:
   bound={1:198,2:174}[u];fs=[B.prim(B.interpolate(col))for col in zip(*(at(j,u)for j in range(2,bound+3)))];assert list(map(sha,fs))==z['original'] and B.prim(reduce(lambda a,b:a.gcd(b),fs))==X**z['power']*Z(z['field'])
   print('single vertical',u,bound+1,'original diagonal grids and all three independently recovered projected polynomials matched')
   for rec in z['parts']:physical(rec)
if __name__=='__main__':main()
