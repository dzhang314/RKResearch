"""Separate ordered-coordinate elimination and literal fifth-free, four-stage Legendre reconstruction."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpz_mod_mpoly_ctx as MC,nmod_poly as P,fmpz_mod_poly_ctx as MP,fq_default_ctx as FF,fq_default_poly_ctx as FP
from itertools import combinations,permutations
from math import comb,prod
import json
D=Path(__file__).resolve().parent
def load(n,t):return SourceFileLoader(n,str(D.parent/t)).load_module()
tw=load('finalCenterLiteralRootTensors','sdirk-eight-depth-eight-central-twin-clocks-distinct/direct.py');leg=load('finalCenterLiteralQuartic','sdirk-eight-depth-nine-unequal-ratios-finite-diagonals/direct.py');phy=load('finalCenterLiteralFourth','sdirk-eight-depth-eight-double-four-finite-diagonals/direct.py')
def strict(p,h):
 T=MC.get(('g','u','v'),p);g,u,v=T.gens();A=MC.get(('g','u'),p);G,U=A.gens();cvt=lambda f:T.from_dict({k:int(a)%p for k,a in f.to_dict().items()});M,K=cvt(h[0]),cvt(h[3]);sw=lambda f:T.from_dict({(i,k,j):t for(i,j,k),t in f.to_dict().items()})
 for _ in range(2):
  for c,m in [(2,1),(1,2),(0,3)]:
   def jet(z,i):return sum(int(a)*comb(k,i)*c**(k-i)*G**j*U**l for(j,l,k),a in z.to_dict().items()if k>=i)
   f=[jet(M,i)for i in range(m)];q=[]
   for i in range(m):
    z,r=divmod(jet(K,i)-sum(f[j]*q[i-j]for j in range(1,i+1)),f[0]);assert r.is_zero();q.append(z)
   n=K-M*sum(T.from_dict({(j,l,0):int(a)for(j,l),a in y.to_dict().items()})*(v-c)**i for i,y in enumerate(q));K,r=divmod(n,(v-c)**m);assert r.is_zero()
  M=sw(M);K=sw(K)
 return M,K
def fit(q,h,g,sigma,pi):
 F=lambda t:q(t)%h
 def iv(t):
  a,b,_=F(t).xgcd(h);assert a.is_one();return F(b)
 def det(m):
  n=len(m);z=F(0)
  for perm in permutations(range(n)):
   a=F((-1)**sum(perm[i]>perm[j]for i in range(n)for j in range(i)))
   for i,j in enumerate(perm):a=F(a*m[i][j])
   z=F(z+a)
  return z
 def solve(mat,rhs):
  d=iv(det(mat));return [F(d*det([[rhs[j]if i==t else x for i,x in enumerate(row)]for j,row in enumerate(mat)]))for t in range(len(mat))]
 G=F(g);u=F(q.gen());v=F(q([sigma])-u);one=F(1);zero=F(0);W=lambda w:F(phy.B.hist(G,u,v,w));a=F(W('CNN')*iv(W('INN')));dd=F(W('NNC')*iv(W('INN')))
 # Actual lower triangular rows, read directly at zero and unit possible taps. No fourth primitive U/V.
 def prefix(s,clock):
  t=F(G*s);beta=F(1+2*s-s*s);cs=[G,F(G+t)];ns=[[],[t]]
  def equations(row):
   rows=ns+[row]
   def N(w):return [F(sum((y*x for y,x in zip(r,w)),zero))for r in rows]
   def A(w):return [F(G*j+k)for j,k in zip(w,N(w))]
   ac=A(cs);d=[F(y-x**2*iv(2))for y,x in zip(ac,cs)]
   return [F(sum(row,zero)+G-cs[-1]),F(2*A([F(x*x)for x in cs])[-1]-A(ac)[-1]-cs[-1]*ac[-1]),F((cs[-1]-G)*d[-1]-beta*N(d)[-1])],d
  for x in [F(G+2*t),clock]:
   i=len(cs);cs.append(x);z=equations([zero]*i)[0];rows=list(zip(*[[F(y-x)for y,x in zip(equations([one if j==k else zero for k in range(i)])[0],z)]for j in range(i)]))
   for take in combinations(range(3),i):
    mat=[rows[j]for j in take]
    if det(mat).gcd(h).is_one():break
   else:raise AssertionError('literal true prefix rank loss')
   rv=solve(mat,[-z[j]for j in take]);vals,ds=equations(rv);assert all(p.is_zero()for p in vals);ns.append(rv)
  return cs,[F(2*y*iv(G**2))for y in ds]
 cs,z=prefix(u,a);csR,zR=prefix(v,F(1-dd));csR=[F(1-x)for x in csR]
 def lg(t):return F(70*t**4-140*t**3+90*t**2-20*t+1)
 def local(xs,zs,t):
  d=zero;p=zero
  for i,x in enumerate(xs):
   w=one
   for j,y in enumerate(xs):
    if j!=i:w=F(w*(t-y)*iv(x-y))
   d=F(d+w*zs[i]);p=F(p+w*lg(x)*iv(zs[i]))
  return p,d
 A=[local(cs[:3],z[:3],R)for R in csR[:3]]
 mat=[[p,-d,w]for(p,d),w in zip(A,zR[:3])];rhs=[F(lg(x)*iv(w))for x,w in zip(csR[:3],zR[:3])];scale,sB,rB=solve(mat,rhs);assert F(scale*sB-rB).is_zero();B=F(sB*iv(scale));p0,d0=local(cs[:3],z[:3],a);dx=F(lg(a)-z[3]*(p0-B*d0+B*z[3]));assert dx.gcd(h).is_one()
 # Opposite four-stage calculation reuses the same solved same-stage scale, not raw input weights.
 p,d=local(csR[:3],zR[:3],dd);dy=F(lg(dd)-zR[3]*(p-rB*d+rB*zR[3]));assert dy.gcd(h).is_one()
def run():
 h,_=tw.source();gd=leg.literal();data=json.loads((D/'fibres.json').read_text())
 for site in data['places']:
  p=site['p'];m,j=strict(p,h);T=m.context();g,_,_=T.gens();L=T.from_dict({k:int(a)%p for k,a in gd.items()});C,r=divmod(m.resultant(j,2),g**14);assert r.is_zero()and C.degrees()==(42,18,0);a,b=m.resultant(L,2),j.resultant(L,2);r=C.resultant(a,1);s=C.resultant(b,1);assert r.degrees()[0]==5972 and s.degrees()[0]==8672
  common=r.gcd(s);assert common.degrees()==(1964,0,0);gs=common.to_dict();G=P([int(gs.get((i,0,0),0))for i in range(1965)],p);pieces=site['parts'];expected=prod(P(z['gamma'],p)for z in pieces);assert G==P([0,1],p)**512*expected**2 and sum(z.degree()for z,e in expected.factor()[1])==726
  print('ordered (u,v) construction at',p,'degree-5972/8672 projections: whole gcd g^512 times the square of the complete degree-726 residue')
  for part in pieces:
   f=P(part['gamma'],p);mp=MP(p)(part['gamma']);assert mp.is_irreducible();K=FF(modulus=mp,var='g');gv=K.gen();q=FP(K)
   def spec(z):
    d=z.to_dict();dg,dx,_=z.degrees();return q([K(list(map(int,P([int(d.get((i,j,0),0))for i in range(dg+1)],p)%f)))for j in range(dx+1)])
   v=[spec(z)for z in (C,a,b)];theta=v[0].gcd(v[1]).gcd(v[2]);sig=K(part['sigma']);pr=K(part['pi']);assert v[0].degree()==18 and theta==q([pr,-sig,1])and theta.degree()==2
   fit(q,theta,gv,sig,pr);print('literal three-tap prefix and all six endpoint readings: both four-stage quartic mismatches units on whole quadratic, gamma degree',f.degree())
if __name__=='__main__':run()
