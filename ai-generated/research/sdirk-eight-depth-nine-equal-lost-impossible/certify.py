"""A second original-integer elimination, now eliminating the diagonal rather than the ratio."""
from pathlib import Path
from functools import reduce
from flint import fmpz_poly as Z,nmod_poly as FP
import sys,json,hashlib,os
R=Path(__file__).resolve().parent;S=R.parent/'sdirk-eight-depth-nine-equal-lost-eight-candidates';sys.path.insert(0,str(S));import algebraic as a
from importlib.machinery import SourceFileLoader
old=SourceFileLoader('maskcert',str(S/'certify.py')).load_module()
def pp(q):return q//q.content() if q.leading_coefficient()>0 else -q//q.content()
def un(x):return Z([x.to_dict().get((0,j),0)for j in range(x.degrees()[1]+1)])
def data():
 d=json.loads((S/'controls.json').read_text());ph={i:a.build(0,i)for i in [1,-1]};out=[];u0=Z([0,1])
 for i,f0 in enumerate(d['factors'][1:],1):
  g,u,D,_,_=ph[1];fg=sum(c*g**j for j,c in enumerate(f0));nx=lambda v:un(fg.resultant(v,0));U=pp(nx(D));olddeg=U.degree();exp=[]
  for f in [u0,u0-1,u0-2]:
   n=0
   while (U%f).is_zero():U=U//f;n+=1
   exp.append(n)
  assert U.degree()==[5,3,5,15,10,10][i-1] and olddeg==6*(len(f0)-1)
  norms={};masks=[];has=lambda poly:hashlib.sha256((';'.join(map(str,poly))+';').encode()).hexdigest()
  for phase in [1,-1]:
   fs=ph[phase][-1];ss=d['phases'][str(phase)]['masks'];Ns={k:pp(nx(fs[k]))for k in {n for w in ss.values()for n in w['names']}};norms[str(phase)]={n:has(y)for n,y in Ns.items()}
   for n,w in ss.items():
    q=[Ns[k]for k in w['names']];H=reduce(lambda a,b:a.gcd(b),[U]+q);assert H.degree()==0
    lam=next(t for t in range(1,100)if U.gcd(sum(t**j*y for j,y in enumerate(q))).degree()==0)
    masks.append((phase,n,lam,sum(lam**j*y for j,y in enumerate(q))))
  allowed=[]
  for p in [1009,1013,1031,1033,1039,1049,1051,1061]:
   fp=lambda xx:FP(list(map(int,xx)),p);U0=fp(U)
   if U0.degree()!=U.degree():continue
   vs=[fp(t)%U0 for _,_,_,t in masks];prod=FP([1],p)
   for v in vs:prod=prod*v%U0
   t,pa,pb=prod.xgcd(U0)
   if not t.is_one():continue
   allowed.append(dict(p=p,U=list(map(int,U0)),parts=[list(map(int,x))for x in vs],P=list(map(int,prod)),a=list(map(int,pa)),b=list(map(int,pb))))
   if len(allowed)==2:break
  assert len(allowed)==2
  print('degree',len(f0)-1,'diagonal',f0,'full opposite norm degree',olddeg,'removed u, u-1, u-2 powers',exp,'live ratio degree',U.degree(),'; all ten original mask gcds constant; two full polynomial controls',[a['p']for a in allowed])
  out.append(dict(f=f0,U=list(map(int,U)),exp=exp,hashes=norms,receipts=allowed,masks=[[phase,n,lam]for phase,n,lam,_ in masks]))
 return out
if __name__=='__main__':
 j=json.dumps(data(),sort_keys=True,separators=(',',':'))+'\n';p=R/'controls.json'
 if os.environ.get('RK8_EMIT')=='1':p.write_text(j)
 else:assert p.read_text()==j
