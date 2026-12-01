"""Literal physical prefix solves plus two independent cardinal interpolation problems."""
from pathlib import Path
from flint import nmod_poly as U,fmpz_mod_poly_ctx as MP,fq_default_ctx as FF,fq_default_poly_ctx as FP
from importlib.machinery import SourceFileLoader
from itertools import combinations
from math import prod
import json
D=Path(__file__).resolve().parent;ph=SourceFileLoader('cleanSourceLiteralPhysical',str(D.parent/'sdirk-eight-depth-eight-double-four-finite-diagonals/direct.py')).load_module()
def val(s):return [int(a)for a in s.to_list()]
def physical(q,hmod,g,u,x,clk,direction):
 F=lambda a:q(a)%hmod;z=F(0);o=F(1);G=F(g)
 def inv(a):
  b,c,_=F(a).xgcd(hmod);assert b.is_one();return F(c)
 def test(rows,cc,dirn):
  def N(v):return [F(sum((a*b for a,b in zip(row,v)),z))for row in rows]
  def A(v):return [F(a+G*b)for a,b in zip(N(v),v)]
  def C(v):return [F(a*b)for a,b in zip(cc,v)]
  ac=A(cc);dc=F(ac[-1]-cc[-1]**2*inv(2));r=[F(sum(rows[-1],z)+G-cc[-1]),dc,F(2*A(C(cc))[-1]-A(ac)[-1]-cc[-1]*ac[-1])]
  if dirn is not None:
   h=N([o]*len(cc));n2=N(h);H=[F(2*(3*F(u)-2)*(a-G-G*F(u))*j-8*F(u)*t) for a,j,t in zip(cc,h,n2)]
   l,rr=dirn;r.append(F(l*(cc[-1]-x)*H[-1]-rr*rows[-1][3]*H[3]))
  return r
 def addrow(rows,cs,dc):
  n=len(cs)-1;zero=test(rows+[[z]*n],cs,dc);cols=[]
  for j in range(n):cols.append([F(a-b)for a,b in zip(test(rows+[[o if j==k else z for k in range(n)]],cs,dc),zero)])
  mat=list(zip(*cols))
  for sel in combinations(range(len(zero)),n):
   m=[mat[i]for i in sel];det=ph.det(m,F)
   if not det.is_zero():break
  else:raise AssertionError('literal row rank')
  ns=[]
  for j in range(n):ns.append(F(ph.det([[(-zero[i]if j==k else mat[i][k])for k in range(n)]for i in sel],F)*inv(det)))
  assert all(a.is_zero()for a in test(rows+[ns],cs,dc));return ns
 r0=[[],[F(g*u)]];cs=clk[:3];r0.append(addrow(r0,cs,None));r0.append(addrow(r0,clk[:4],None));return [z]+[p[0]for p in r0[1:]]+[addrow(r0,clk[:4]+[cc],d)[0]for cc,d in zip(clk[4:6],direction)]
def cardinal(nodes,i,F,iv):
 q=[F(1)];den=F(1);z=F(0)
 for j,x in enumerate(nodes):
  if j==i:continue
  q=[F((q[k-1]if k else z)-x*(q[k]if k<len(q)else z))for k in range(len(q)+1)];den=F(den*(nodes[i]-x))
 return [F(x*iv(den))for x in q]
def evaluate(q,x,F):
 z=F(0)
 for a in reversed(q):z=F(z*x+a)
 return z
def run():
 witness=json.loads((D/'places.json').read_text());cub=json.loads((D.parent/'sdirk-eight-depth-eight-central-strict-pair-cubic/controls.json').read_text())['coefficients']
 for p,u in [(1031,559),(1009,571)]:
  source=U([sum(a*pow(u,j,p)for k,j,a in cub if i==k)%p for i in range(43)],p);pieces=[r for r in witness if r['p']==p];GG=U([1],p)
  for r in pieces:
   mp=MP(p)(r['gammaFactor']);assert mp.is_irreducible();d=mp.degree();GG*=U(r['gammaFactor'],p)
   k=FF(modulus=mp,var='g')if d>1 else FF(p,1);g=k.gen()if d>1 else k(-int(mp[0])*pow(int(mp[1]),-1,p)%p);s=k(u);q=FP(k);X=q.gen()
   def allwords(v):
    return lambda text:ph.B.hist(g,s,v,text)
   a=allwords(X);dy=a('NNI');m=a('NNN');e=dy*dy*a('CNC')-dy*(a('CNN')*a('INC')+a('NNC')*a('CNI'))+a('CNN')*a('NNC')*a('INI');h=m.gcd(e);assert m.degree()==3 and h.degree()==1;v=-h[0]/h[1];assert val(v)==r['otherRatio'];W=allwords(v);D0=W('INN');assert not D0.is_zero();x=W('CNN')/D0;y=W('NNC')/D0
   def bil(m):
    return [[W('N'+m+'N'),W('C'+m+'N')-x*W('I'+m+'N')],[W('N'+m+'C')-y*W('N'+m+'I'),W('C'+m+'C')-x*W('I'+m+'C')-y*W('C'+m+'I')+x*y*W('I'+m+'I')]]
   B,K=bil(''),bil('C');pencil=[[q([K[i][j],-B[i][j]])for j in range(2)]for i in range(2)];ch=pencil[0][0]*pencil[1][1]-pencil[0][1]*pencil[1][0];assert ch.degree()==2;ch=ch.monic();hp=q([k(a)for a in r['clockFactor']]);assert hp.is_irreducible()and(ch%hp).is_zero()and ch.gcd(ch.derivative()).degree()==0;F=lambda a:q(a)%hp
   def iv(z):
    h,j,_=F(z).xgcd(hp);assert h.is_one();return F(j)
   l=F(X);lm=F(-ch[1]-l);assert not F(l-lm).is_zero();dirs=[]
   for other in (lm,l):
    opts=[[F(K[i][j]-other*B[i][j])for j in range(2)]for i in range(2)]
    dr=next(t for t in opts if not t[0].is_zero());assert all(F(t[0]*dr[1]-t[1]*dr[0]).is_zero()for t in opts);dirs.append(dr)
   cs=list(map(F,[g,g*(1+s),g*(1+2*s),x,l,lm,y,1-g*(1+2*v),1-g*(1+v),1-g]));tap=physical(q,hp,g,s,F(x),cs,dirs);live=cs[1:]
   ca=[cardinal(live,j,F,iv)for j in range(9)];w0=[F(sum((a*iv(i+1)for i,a in enumerate(v)),F(0)))for v in ca];null=[v[-1]for v in ca];f=[F(tap[i]*prod(cs[i]-x for x in cs[6:]))if i<=5 else F(0) for i in range(1,10)]
   dot=lambda a,b:F(sum((x*y for x,y in zip(a,b)),F(0)));t=F(-dot(w0,f)*iv(dot(null,f)));b=[F(0)]+[F(w+t*n)for w,n in zip(w0,null)];v0=[F(w*n)for w,n in zip(b,tap)];nu=v0+[-dot(v0,[evaluate(cardinal(cs[6:],i,F,iv),x,F)for x in cs[:6]])for i in range(4)]
   nn=tap+[F(nu[j]*iv(b[j]))for j in range(6,10)];rp=dot(nu,nn);assert not rp.is_zero();enc=lambda e:val(F(e)[0])if hp.degree()==1 else [(val(a)[0]if not a.is_zero()else 0)for a in F(e)]
   assert [enc(a)for a in b]==r['b']and[enc(a)for a in nu]==r['w']and[enc(a)for a in nn]==r['n']and enc(rp)==r['square']
   print('literal field',p,d,'actual two-root prefix, nine-cardinal quadrature, four-cardinal tail and full strict-square remainder matched')
  assert GG.degree()==42 and source==GG*source.leading_coefficient()
if __name__=='__main__':run()
