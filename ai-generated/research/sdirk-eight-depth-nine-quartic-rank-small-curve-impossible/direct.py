"""Literal Legendre and rooted clock inputs; independent exact gamma slices and two fully padded finite grids."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpz_mpoly_ctx as ZZ,fmpz_poly as Z,nmod_poly as F,nmod_mpoly_ctx as MM
import json
D=Path(__file__).resolve().parent;R=D.parent;du=SourceFileLoader('smallQLiteralSource',str(R/'sdirk-eight-depth-nine-simultaneous-rank-loss-impossible/direct.py')).load_module();lit=du.lit
def pos(z):return z//(z.content()if z.leading_coefficient()>0 else -z.content())
def sym(z):
 K=ZZ.get(('u','v'));a,b=K.gens();cc=ZZ.get(('g','S','P'));out={};co=z.to_dict()
 for i in range(z.degrees()[0]+1):
  u=K.from_dict({(j,k):c for(l,j,k),c in co.items()if i==l})
  while not u.is_zero():
   (j,k),v=next(iter(u.terms()));assert j>=k;out[i,j-k,k]=v;u-=v*(a+b)**(j-k)*(a*b)**k
 return pos(cc.from_dict(out))
def qinputs():
 K=ZZ.get(('g','u','v'));g,u,v=K.gens();sgn=(1,-2,1)
 def interp(s,rev):
  be=1+2*s-s*s;k=4*s-be*(2-s);r=k*(1+4*s-4*s*s)+4*s*s*(3*s-2);l=k*be*r;y=[g*(1+i*s)for i in range(3)]
  if rev:y=[1-x for x in y]
  l4=lambda x:70*x**4-140*x**3+90*x*x-20*x+1
  def summ(vals):
   rows=[(y[(i+1)%3]*y[(i+2)%3],-y[(i+1)%3]-y[(i+2)%3],1)for i in range(3)];return [sum(sgn[i]*vals[i]*rows[i][j]for i in range(3))for j in range(3)]
  return summ([l*l4(y[0]),k*r*l4(y[1]),k*k*be*l4(y[2])]),summ([l,l*be,r*r*be])
 a,b=interp(u,False);x,y=interp(v,True);det=lambda *rows:lit.old.det(list(zip(*rows)))
 cs=[]
 for z in (det(a,b,y),det(x,b,y),det(x,a,y),det(x,a,b)):
  mixed=[(v,e)for v,e in z.factor()[1]if v.degrees()[1]>0 and v.degrees()[2]>0];assert len(mixed)==1 and mixed[0][1]==1;cs.append(mixed[0][0])
 out=[]
 for h,k in (cs[:2],cs[2:]):
  rr,rem=divmod(h-k,u-v);assert rem.is_zero();out.extend((sym(h+k),sym(rr)))
 return out,sym(K.from_dict(lit.old.literal()))
def external(C,E,S,data):
 p=data['p'];K=MM.get(('s','p'),p);fp=lambda t:F([int(z%p)for z in t],p)
 def tab(x):
  d=x.to_dict();n=x.degrees()[0];return {(j,k):fp([d.get((i,j,k),0)for i in range(n+1)])for j,k in {(j,k) for i,j,k in d}}
 e,f=map(tab,(E,S));cl=C.to_dict();cd=[fp([cl.get((i,j),0)for i in range(5)])for j in range(4)];target=F(data['z'],p)
 def ate(t,y):return K.from_dict({k:int(pol(y))for k,pol in t.items()})
 def fin(a,j):
  ak=a.to_dict();sg=int(a.degrees()[0]);return F([int(ak.get((i,j),0))for i in range(sg+1)],p)
 def inside(a,b):
  if a.is_zero()or b.is_zero():return F([],p)
  m,n=int(a.degrees()[1]),int(b.degrees()[1])
  if m<5 and n<18:return F([],p)
  raw=a.resultant(b,1);z=fin(raw,0)if not raw.is_zero()else F([],p)
  return z*fin(a,m)**(18-n)*fin(b,n)**(5-m)*(-1 if (5-m)*18%2 else 1)
 cap=4*144+3*318;assert cap<p
 for y in range(cap+1):
  a=F([int(t(y))for t in cd],p);b=inside(ate(e,y),ate(f,y));m,n=a.degree(),b.degree()
  if min(m,n)<0 or(m<3 and n<144):z=0
  else:z=int(a.resultant(b))*pow(int(a[m]),144-n,p)*pow(int(b[n]),3-m,p)*(-1 if (3-m)*144%2 else 1)
  assert z%p==int(target(y)),(p,y)
 print(p,'all 1531 independent two-step scalar sections reproduce the full clock Segre companion; specialized degree drops padded at both eliminations',flush=True)
def run():
 E,S=qinputs();v=du.slices(E[0],E[1]);C=pos(next(s for s,e in v.factor()[1]if s.degrees()==(4,3)))
 W=[pos(du.slices(E[0],z))for z in E[2:]]
 def one(a):
  z=C.resultant(a,1);d=z.to_dict();return pos(Z([d.get((i,0),0)for i in range(z.degrees()[0]+1)]))
 A,B=map(one,W);d=A.gcd(B);assert (A.degree(),B.degree(),d.degree())==(471,453,273);assert not any(list(d)[:6]) and d[6];d=Z(list(d)[6:]);print('literal three-node Legendre interpolation and 69 rooted clock sections; exact independent original inner and outer determinants, original gcd degree 273 and strict degree 267',flush=True)
 for data in json.loads((D/'controls.json').read_text()):
  p=data['p'];red=F(list(map(int,d)),p);assert list(map(int,red))==data['d'];external(C,E[0],S,data);assert red.gcd(F(data['z'],p)).is_one()
if __name__=='__main__':run()
