"""All complete quotient fibres of the unrestricted fifth product, with raw rank and actual F3^2."""
from pathlib import Path
from hashlib import sha256
from itertools import combinations
from functools import reduce
from math import factorial,comb,prod
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-second-slack-fourth-product-cover'))
import product
from flint import nmod_poly as P,fq_default_ctx as FQ,fq_default_poly_ctx as PC,fmpz_mod_poly_ctx
expected={(191,0):(185,1,4,180),(191,1):(186,2,4,180),(233,0):(186,2,4,180),(233,1):(185,1,4,180)}
def coords(x):return list(map(int,x.to_list()))
def det(A):
 if len(A)==1:return A[0][0]
 return sum((-1)**j*a*det([r[:j]+r[j+1:]for r in A[1:]])for j,a in enumerate(A[0]))
def square(F,Pol,p,q,u,z,x,pi):
 """Closed rational marked mass formulas, with every pivot in the actual residue field."""
 I=7*q;T=I+2;X=Pol.gen();one=Pol.one();zero=F(0); H=[F(u),F(2-u),F(2*q),z,F(3*q),F(4*q),x];a,c=H[5],H[4]
 def nz(y):assert not y.is_zero();return y
 assert all(not (s-t).is_zero()for s,t in combinations(H,2))
 inv=lambda v:F(1)/nz(v)
 fact=lambda a,b:F(a)/F(b)
 L=lambda n:Pol([sum((fact(comb(n,j)*comb(j,k)*(-1)**(n-j),factorial(j))for j in range(k,n+1)),zero)for k in range(n+1)])
 L3,L4=L(3),L(4)
 mu=lambda n,f:sum((v*sum((fact(comb(n,i)*comb(j,k)*(-1)**(n-i+j-k)*factorial(k),factorial(i+k+1))*T**(i+k)for i in range(n+1)for k in range(j+1)),zero)for j,v in enumerate(f.coeffs())),zero)
 node=lambda l:prod((X-o for o in l),start=one)
 U=node(H[:4]);uc=nz(U(c));la=nz(mu(7,one));sc=nz(mu(4,U)*inv(la))
 nu=lambda r,s:mu(3,(X-r)*(X-s)*L3)
 nca=nz(nu(c,a));mn=mu(3,(X-a)*U)
 J=Pol([(c*mn-sc*nu(zero,a))*inv(nca),(-mn+sc*mu(3,(X-a)*L3))*inv(nca)])
 C=-mu(3,U+J*L3)*inv(la);K=U+J*L3+C*L4;assert mu(2,K).is_zero();D=nz(mu(2,X*K));Y=mu(2,X*X*K)
 S=D*X*X-Y*X+D*pi;rho=mu(2,S*L4)*inv(la);V=lambda f:mu(2,S*f)-rho*mu(3,f);k0,k1=V(L3),V(X*L3);ww=[];f3=[]
 for i,h in enumerate(H):
  if i<4:
   Uj=node(H[:i]+H[i+1:4]);AA=(c-h)*(uc*mu(3,Uj*(X-x)*(X-a))-sc*nu(x,a)*Uj(c))
   WW=rho*AA+(h-a)*uc*((h-x)*(c-h)*(V(Uj)+J[1]*k0)-J(h)*((x+c-h)*k0-k1))
   g=Uj(h)*(h-a)*uc*(c-h)*(h-x);f3.append(zero)
  elif i==4:
   AA=sc*nu(x,a);WW=rho*AA+(c-a)*sc*(k1-x*k0);g=uc*(c-a)*(c-x);f3.append(uc*inv(sc))
  elif i==5:
   AA=(c-a)*mu(3,U*(X-x))-sc*nu(x,a);WW=rho*AA;g=U(a)*(c-a)*(a-x);f3.append(-U(a)*nu(c,x)*inv(AA))
  else:
   AA=-nca*J(x);WW=rho*AA+J(x)*(x-a)*(c*k0-k1);g=(x-c)*(x-a)*U(x);f3.append(-U(x)*inv(J(x)))
  ww.append(WW*inv(g)*inv(S(h)))
 obs=[(X**i,[h**i for h in H])for i in range(3)]+[(L3,f3),(X*L3,[h*f for h,f in zip(H,f3)]),(L3*L3,[g*g for g in f3])]
 m0,m1,m2,n0,n1,ss=[mu(2,f)-sum((w*v for w,v in zip(ww,V)),zero)for f,V in obs]
 return det([[m0,m1,n0],[m1,m2,n1],[n0,n1,ss]])
def exact(p,q,order):
 u,m,rows,z0,pr=product.projections(p,q,order);h=None;resout=[]
 for i,j in [(0,1),(2,3),(0,2),(3,4)]:
  f=product.uni(pr[i].resultant(pr[j],'z'),p);h=f if h is None else h.gcd(f);resout.append((f.degree(),h.degree()))
 assert h.gcd(h.derivative()).is_one();fc=h.factor()[1]
 assert sum(f.degree()for f,e in fc)==h.degree()and all(e==1 for f,e in fc)
 print('place',p,q,'donor',u,'four projected degree/cumulative gcd',resout,'complete reduced support degree',h.degree())
 log=[];tally=[0]*3
 for fac,e in fc:
  F=FQ(modulus=fmpz_mod_poly_ctx(p)(list(map(int,fac))),fq_type='FQ_NMOD');C=PC(F);w=F.gen();hh=fac.degree()
  def pz(r):
   dd=r.to_dict();n,k=r.degrees()
   return C([F([int(dd.get((j,l),0))for l in range(k+1)])for j in range(n+1)])
  zz=[pz(r)for r in pr];zind=next(i for i,(a,b)in enumerate(zip(zz,pr))if a.degree()==b.degrees()[0]);zg=reduce(lambda a,b:a.gcd(b),zz)
  rec=dict(modulus=list(map(int,fac)),z_pivot=zind)
  if zg.is_one():
   rec['tag']='no z';tally[0]+=hh;print('  degree',hh,'no common z after full pivot',zind);log.append(rec);continue
  assert zg.degree()==1;z=-zg[0]/zg[1];rec['z']=coords(z)
  def px(f):
   n,k,l=f.degrees();co=[F(0)for _ in range(k+1)];zp=[z**i for i in range(n+1)];wp=[w**i for i in range(l+1)]
   for(j,i,l),v in f.to_dict().items():co[i]+=int(v)*zp[j]*wp[l]
   return C(co)
  xx=[px(f)for f in m];xi=next(i for i,f in enumerate(xx)if f.degree()==4);xg=reduce(lambda a,b:a.gcd(b),xx);assert xg.degree()==1;x=-xg[0]/xg[1]
  rec.update(x_pivot=xi,x=coords(x))
  if z==F(4*q):
   rr=[[px(f)(x)for f in row]for row in rows];healthy=[0,1,2,4,6]
   ix=next(ix for ix in combinations(healthy,4)if not det([rr[k]for k in ix]).is_zero());v=det([rr[k]for k in ix]);rec.update(tag='seventh',subset=ix);tally[1]+=hh
  else:v=square(F,C,p,q,u,z,x,w);rec['tag']='square';tally[2]+=hh
  assert not v.is_zero();rec.update(unit=coords(v),norm=int(v.norm()));assert rec['norm']%p;log.append(rec)
  print('  degree',hh,'unit z/x pivots',zind,xi,rec['tag'],'norm',rec['norm'])
 assert (h.degree(),*tally)==expected[p,order];print('  residue degrees accounted: no common head, original seventh necessary minor, physical squared Gram',tally)
 return dict(p=p,q=q,u=u,order=order,support=list(map(int,h)),parts=log)
def main():
 dest=Path(__file__).with_name('quotient-fibres.json');facts=[]
 for p,q in((191,138),(233,35)):
  for ord in range(2):facts.append(exact(p,q,ord))
 raw=json.dumps(facts,indent=1)+'\n'
 if '--emit'in sys.argv:dest.write_text(raw)
 else:assert dest.read_text()==raw
 print('all original simultaneous fibres exhausted; checked canonical quotient coordinates',sha256(raw.encode()).hexdigest())
if __name__=='__main__':main()
