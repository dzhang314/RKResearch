"""Literal early linear elimination, independent true 3x9 resultants, Lagrange integrals and 5x5 physical separating minors."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
from flint import fmpz_poly as Z,fmpq_poly as Q,nmod_poly as NP,fq_default_ctx as Fq,fmpz_mod_poly_ctx as PC
from itertools import permutations
import json
R=Path(__file__).resolve().parent;full=SourceFileLoader('long',str(R.parent/'sdirk-eight-depth-eight-long-ordinary-finite-diagonals/direct.py')).load_module();five=full.literal;hist=five.B.hist;data=json.loads((R/'places.json').read_text());X=Z([0,1]);O=Z([1]);Z0=Z([])
def det(A):
 n=len(A);z=0
 for s in permutations(range(n)):
  y=(-1)**sum(i>j for k,i in enumerate(s) for j in s[k+1:]);
  for i,j in enumerate(s):y=y*A[i][j]
  z+=y
 return z
def prefix():
 u=X;b=1+2*u-u*u;k=4*u-b*(2-u);t=3*u-2;D=det([[2*t*u*u,Z0,Z0,-k],[-4*u*u,u,Z0,O],[Z0,-k,6*t*u*u,Z0],[Z0,-3*u*(4+b)+4*b,24*u*u*(2*u-1),3*b]]);q,r=divmod(D,2*u**4*(u-2)*(u-1)**2);assert r.is_zero();assert len(q.factor()[1])==1 and q.factor()[1][0][0]==u;print('independent true signed first-block 4x4 compatibility determinant, no z2 or z3 divisions')
def sf(g,u,v):
 w=lambda s:hist(g,u,v,s);L=w('NNN');c=w('NCN');d=w('NNC');qi=w('NIN');A=qi**2*w('NCC')-(qi*c)*w('NIC')-(qi*d)*w('NCI')+c*d*w('NII');return L,A
def interp(z):
 w=Q([1]);out=Q([]);i=0;z=list(z)
 while z:out+=w*z[0];z=[b-a for a,b in zip(z,z[1:])];w=w*Q([-i-2,1])/(i+1);i+=1
 assert out.denom()==1;return out.numer()
def projections():
 for u in [1,2]:
  P=five.exact(3,X,u);ys=[]
  for n in range(2,117):
   L,F=sf(n,u,X);assert L.degree()==3 and F.degree()==9;ys.append(L.resultant(F))
  T=interp(ys);G=P.gcd(T);q=X**(36 if u==1 else 54)
  for r in data:
   if r['u']==u:q*=Z(r['diagonal'])**(2 if len(r['diagonal'])==4 else 1)
  assert G==G.content()*q or G==-G.content()*q;print('literal full diagonal polynomials',u,P.degree(),T.degree(),'all primitive factors matched')
def enc(q):return list(map(int,q.to_list()))
def fiber(r,d):
 p=r['p'];g0=r['g'];u=r['u'];a=NP(d['v'],p)
 if a.degree()==1:f=Fq(p,1);v=f(-int(a[0])*pow(int(a[1]),-1,p)%p)
 else:f=Fq(modulus=PC(p)(list(map(int,a))),var='v');v=f.gen()
 g=f(g0);z=f(0);o=f(1);w=lambda s:hist(g,u,v,s);D=w('NNI');assert not D.is_zero();cl=[g*(2 if u==1 else 1),w('NCN')/D,w('NNC')/D,1-g*(1+2*v),1-g*(1+v),1-g];assert list(map(enc,cl))==d['cl'];fr=full.front(g,f(u));
 def poly(cs):
  q=[o]
  for t in cs:q=[a-t*b for a,b in zip([z]+q,q+[z])]
  return q
 def integ(q,j):return sum((a*sum((h*full.rd(g,s+'C'*i+'N'*j) for s,h in fr),z) for i,a in enumerate(q)),z)/40320
 def weights(j):
  out=[]
  for k,c in enumerate(cl[:j+1]):
   others=cl[:k]+cl[k+1:j+1];den=o
   for h in others:den*=c-h
   assert not den.is_zero();out.append(integ(poly(others),5-j)/den)
  return out
 rr=list(map(weights,range(6)));piv=[a[-1] for a in rr];assert list(map(enc,piv))==d['piv'];bb=rr[-1];assert list(map(enc,bb))==d['weights'];N=[[]]
 for j in range(1,6):
  c=rr[j];b=rr[j-1];N.append([(b[i]-sum((c[k]*N[k][i] for k in range(i+1,j)),z))/c[j] for i in range(j)])
 # Work directly on the other-direction true signed columns weighted by the six recovered endpoint products, then normalize.
 c=[1-a for a in cl[::-1]];b=bb[::-1];
 def nn(w):return [sum((N[5-j][5-i]*w[j] for j in range(i)),z) for i in range(6)]
 def aa(w):return [a+g*x for a,x in zip(nn(w),w)]
 def cc(w):return [y*x for y,x in zip(c,w)]
 def RR(w):return [(x-y-t)/a for x,y,t,a in zip(cc(aa(w)),aa(cc(w)),aa(aa(w)),b)]
 uv=[(x-y/2)/a for x,y,a in zip(aa(cc(b)),cc(cc(b)),b)];M=[RR(c) for c in [b,cc(b),cc(cc(b)),nn(nn(b))]];assert list(map(enc,uv))==d['defect'] and [list(map(enc,row)) for row in M]==d['cols'];A=M+[[q*q for q in uv]]
 for j in [4,5]:assert not det([[row[k] for k in [0,1,2,3,j]] for row in A]).is_zero()
 Q=poly(cl);q=[sum((c/(i+j+1) for i,c in enumerate(Q)),z) for j in [0,1]];assert list(map(enc,q))==d['nod'] and all(not t.is_zero() for t in q)
if __name__=='__main__':
 prefix();projections()
 for r in data:
  p,g=r['p'],r['g'];y=NP([0,1],p);L,F=sf(g,r['u'],y);G=L.gcd(F);poly=NP([1],p)
  for d in r['parts']:poly*=NP(d['v'],p);fiber(r,d)
  assert G==poly and L.degree()==3;print('literal six-prefix signed and ordinary cases, every rear factor at',p,g,'both separating minors and both ordinary nodal reads live')
