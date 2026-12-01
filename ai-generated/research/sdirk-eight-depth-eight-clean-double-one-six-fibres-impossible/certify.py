"""Original-field monic divisions, then complete residual v fibers without reducing a physical denominator."""
from pathlib import Path
import json,sys
D=Path(__file__).resolve().parent;C=D.parent/'sdirk-eight-depth-eight-clean-double-one-six-field-cover';sys.path.insert(0,str(C))
from fits import build,heads,facts
from math import prod
from flint import fmpq_poly as K,fmpz_poly as Z,nmod_poly as F,nmod_mpoly_ctx as MF
factors={k:Z(list(map(int,s)))for k,s in json.loads((C/'fields.json').read_text()).items()};lines=json.loads((D/'lines.json').read_text());raw=facts()
places={'72':[(65537,20812),(786433,786283)],'42':[(786433,354537),(1009,840)],'84':[(65537,41356),(1009,641)],'3:1':[(65537,62469),(786433,35684)],'3:2':[(1013,657),(1019,707)],'3:3':[(65537,59178),(1021,691)]}
def read(key):
 d={(i,j):int(c)for i,j,c in raw[key]};mg,mv=[max(row[k]for row in d)for k in (0,1)];return [K([d.get((i,j),0)for i in range(mg+1)])for j in range(mv+1)]
def line(k):
 m=K(factors[k]);z=lines[k];return K(list(map(int,z['site'])))/int(z['den'])%m
def split(f,u,m):
 a=f[-1];ret=[a]
 for c in f[-2:0:-1]:a=(c-u*a)%m;ret.append(a)
 return ret[::-1],(f[0]-u*a)%m
def exact(k):
 m=K(factors[k]);u=line(k);d=[t%m for t in read('D42')];q=[t%m for t in read('L'if k in ('72','42')else'D9')]if k in ('42','72','84')else[K([-{'3:1':2,'3:2':1,'3:3':0}[k]]),K([1])]
 assert not split(q,u,m)[1]
 for _ in range(lines[k]['mult']):
  d,r=split(d,u,m);assert not r
 assert split(d,u,m)[1] and len(d)-1==(15 if k=='42'else 17) and d[-1]
 return d
def ruleval(k,p,g):
 f=F(list(map(int,factors[k])),p);assert f.degree()==factors[k].degree()and not f(g) and f.derivative()(g)
 def val(z):
  assert int(z.denom())%p;return int(F(list(map(int,z.numer())),p)(g))*pow(int(z.denom()),-1,p)%p
 return val
def gspec(z,p,g):
 M=MF.get(('v','x'),p);r={};ps=[pow(g,i,p)for i in range(z.degrees()[0]+1)]
 for(i,j,k),y in z.to_dict().items():r[j,k]=r.get((j,k),0)+ps[i]*int(y)
 return M.from_dict({k:y%p for k,y in r.items()})
def result(a,b,p):
 z=a.resultant(b,1)
 if z.is_zero():return F([],p)
 return F([int(z.to_dict().get((k,0),0))for k in range(z.degrees()[0]+1)],p)
def main():
 polys=[*heads(),*build()[0]];jobs=[];wits=[]
 for k in places:
  q=exact(k);row=[]
  for p,g in places[k]:
   ev=ruleval(k,p,g);full=F([ev(t)for t in read('D42')],p);d=F([ev(t)for t in q],p);t=F([ev(line(k)),1],p);assert full.degree()==18 and d.degree()==len(q)-1 and full==d*t**lines[k]['mult']
   seq=[gspec(z,p,g)for z in polys];assert [z.degrees()[1]for z in seq]==[3,3,13,14];zz=[result(seq[i],seq[j],p)for i,j in ((0,2),(1,2),(0,3),(1,3))];z=d;stair=[];w=F([],p)
   for s in zz:z=z.gcd(s);stair.append(z.degree())
   assert z.is_one();dmod=[s%d for s in zz]
   for l in range(1,100):
    w=sum((r*pow(l,i,p)for i,r in enumerate(dmod)),F([],p))%d
    if d.gcd(w).is_one():break
   assert d.gcd(w).is_one();jobs.append([p,list(map(int,d)),list(map(int,w))]);row.append((p,g,d.degree(),int(d.leading_coefficient()),stair,l));wits.append([k,p,g,list(map(int,d)),[list(map(int,e))for e in dmod]])
  print(k,'exact forbidden multiplicity',lines[k]['mult'],'complete good places (p,g,degree,unit,gcds,combined slope)',row,flush=True)
 return jobs,wits
if __name__=='__main__':
 jobs,wits=main();dump=lambda z:json.dumps(z,separators=(',',':'))+'\n'
 for name,t in [('controls.json',jobs),('direct-targets.json',wits)]:
  if '--emit' in sys.argv:(D/name).write_text(dump(t))
  else:assert(D/name).read_text()==dump(t)
