"""Independent literal rooted heads, exact integral sections and translated Taylor checks."""
from source import D,R,SourceFileLoader,ZZ,Z,F
from math import comb
from fractions import Fraction as Fr
from flint import fmpq_poly as Q
import json
du=SourceFileLoader('clockOneDirectSections',str(R/'sdirk-eight-depth-nine-simultaneous-rank-loss-impossible/direct.py')).load_module()
ld=du.lit.old
sd=SourceFileLoader('clockOneDirectSym',str(R/'sdirk-eight-depth-nine-quartic-rank-small-curve-impossible/direct.py')).load_module()
ff=SourceFileLoader('clockOneDirectEdges',str(R/'sdirk-eight-depth-nine-simultaneous-rank-loss-impossible/faces.py')).load_module()
def pos(z):return z//(z.content()if z.leading_coefficient()>0 else -z.content())
def data():
 C=ZZ.get(('g','u','v'));g,u,v=C.gens();k=ZZ.get(('u','v'));rr,ss=k.gens();ssx=[]
 for h in range(2,17):
  v0,v1,v2,v3=[ld.coefficients(h,rr,ss,a,b)for a,b in ((0,0),(1,0),(0,1),(1,1))]
  j=[[x,y-x,z-x,t-z-y+x]for x,y,z,t in zip(v0,v1,v2,v3)]
  w=ld.coefficients(h,rr,ss,0,0,True)[2][0][0];ssx.append([q.to_dict()for row in j for q in row]+[w.to_dict()])
 def interp(ds):
  out={};keys=set.union(*(set(d)for d in ds))
  for j,k in keys:
   z=ld.B.interpolate([int(d.get((j,k),0))for d in ds]);assert z.degree()<=12
   for i,a in enumerate(z):
    if a:out[i,j,k]=a
  return C.from_dict(out)
 *J,W=[interp(v)for v in zip(*ssx)];W=pos(W);A,B,C=J[:4],J[4:8],J[8:12];U=u**3*(u-1)**2*(u-2);V=v**3*(v-1)**2*(v-2)
 def fact(a,b,i,j,guard):
  h=a[i]*b[j]-a[j]*b[i];q,r=divmod(h,guard);assert r.is_zero()and q*guard==h;return pos(q)
 h=fact(A,B,1,2,(u-v)*g**3*W);m=fact(A,B,1,3,g**2*V*W);n=fact(A,B,2,3,g**2*U*W);y=fact(A,C,1,3,g**3*V)
 z=fact(A,B,0,3,g**3);j=fact(A,C,1,2,g**3)
 def swap(x):return x.context().from_dict({(i,k,j):v for(i,j,k),v in x.to_dict().items()})
 def dif(x,y):q,r=divmod(x-y,u-v);assert r.is_zero();return q
 e=list(map(sd.sym,[h,m+n,dif(m,n),dif(y,swap(y)),z+swap(z),j+swap(j)]));p,q=[pos(du.slices(e[0],w))for w in e[1:3]]
 G=p.context().gens()[0];L=pos(p.gcd(q)//G**5);assert L.degrees()==(36,12)
 W=[pos(du.slices(e[2],f))for f in e[3:]];assert [f.degrees()for f in W]==[(136,73),(172,96),(177,96)]
 print('15 independent integer rooted-word pencil diagonals; lexical symmetric descent and five full integral gamma-section interpolations recover the planar carrier and all three original pi-resultants',flush=True);return L,W
def lost(L,R):
 # The sole twice-common Newton initial root is simple. Reconstruct its next two ordinary-gamma jets.
 def expansion(F):
  ans={}
  for(i,j),a in F.to_dict().items():
   for k in range(int(j)+1):ans[int(i)+k,k]=ans.get((int(i)+k,k),0)+int(a)*comb(int(j),k)*3**(int(j)-k)
  ans={q:a for q,a in ans.items()if a};mn=min(i for i,j in ans);return mn,[Z([ans.get((mn+l,k),0)for k in range(F.degrees()[1]+1)])for l in range(3)]
 lv,ls=expansion(L);rv,rs=expansion(R);assert (lv,rv)==(4,22)
 t=27;assert ls[0](t)==rs[0](t)==0;v=ls[0].derivative()(t);assert v
 c=Q([-ls[1](t)])[0]/v;e=-(ls[2](t)+ls[1].derivative()(t)*c+ls[0].derivative().derivative()(t)*c*c/2)/v
 assert (c,e)==(-360,30546);assert rs[0].derivative()(t)*c+rs[1](t)==0
 h=rs[2](t)+rs[1].derivative()(t)*c+rs[0].derivative().derivative()(t)*c*c/2+rs[0].derivative()(t)*e
 assert abs(h)==1154947385939938246656000;return 2
def newton(L,R):
 for inf in (False,True):
  A=ff.xd(L,inf);B=ff.xd(R,inf);a,b=ff.ords(A),ff.ords(B);total=Fr(a[max(a)][0]*max(b));count=0;special=0;report=[]
  for s in ff.slopes(a):
   f,h=[Z(ff.face(z,s,0))for z in (a,b)];n=f.degree()
   if not n:continue
   total+=n*ff.val(b,s);count+=n
   for q,m in f.factor()[1]:
    if not(h%q).is_zero():continue
    mq=Q(q);left=ff.ords(ff.shift(A,s,mq));right=ff.ords(ff.shift(B,s,mq));k0=0
    for t in ff.slopes(left):
     if t<=0:continue
     lf,rf=[ff.face(z,t,Q([]))for z in(left,right)];l=len(lf)-1
     if not l:continue
     gc=ff.gcdk(lf,rf,mq);cost=ff.val(right,t)
     if len(gc)>1:
      assert not inf and s==0 and t==1 and q==Z([-3,1])and l==1 and len(gc)==2
      cost+=lost(L,R);special+=1
     k0+=l;total+=cost*l*q.degree()/s.denominator
     report.append((str(q),str(s),str(t),l,str(cost)))
    assert k0==m
  assert (count,special,total)==(12,0 if inf else 1,-4008 if inf else 210);print('independent original',('infinity'if inf else'origin'),'twelve Laurent roots; order',total,'translated costs',report,flush=True)
def main():
 L,W=data();newton(L,W[0]);rows=json.loads((D/'controls.json').read_text())
 for r in rows:
  p=r['p'];a,b,c=du.calc(p,L,W);f=F(r['d'],p);h=F(r['w'],p)
  assert a==f*F([0,1],p)**210 and list(map(int,b))==r['outs'][0]and list(map(int,c))==r['outs'][1]and (b+r['co']*c)%f==h and h.gcd(f).is_one()
  print('independent three complete outer arrays',p,'full strict degree',f.degree(),'coprimality degree zero',flush=True)
if __name__=='__main__':main()
