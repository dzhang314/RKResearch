from original import *
from fibers import scan
from pathlib import Path
from math import prod
import hashlib,json
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'sdirk-eight-undetected-five-active-ordinary-fourth-sixth-eighth'))
from receipt import vec,emit,crt
from stock_source import build
def packs(items,limit=480):
 out=[];part=[];d=0
 for f,w in sorted(items,key=lambda t:(t[0].degree(),list(map(int,t[0].coeffs())))):
  if part and d+f.degree()>limit:out.append(part);part=[];d=0
  part.append((f,w));d+=f.degree()
 if part:out.append(part)
 return out
def main():
 rec={};height={}
 for slot in (0,1):
  P,J,U,pr,inner=project(slot);height.update({'s'+str(slot)+nm:ls for nm,ls in pr.items()})
  for p,vs in ((20353,(2922,17431)),(28921,(6095,22826))):
   R=nmod_poly(list(map(int,U.coeffs())),p);D=R.derivative();M=nmod_poly([1],p);pols=R.factor()[1];assert R.degree()==U.degree() and R.gcd(D)==1
   for i,ps in enumerate(packs(pols)):
    q=prod([f for f,e in ps],start=nmod_poly([1],p));assert all(e==1 for f,e in ps);M*=q;rec['s'+str(slot)+'Etale'+str(i)+'At'+str(p)]=(p,vec(q,D%q))
   assert M==R/R.leading_coefficient()
   for v in vs:
    sf,ledger=scan(p,v,slot,P,J,inner);M=nmod_poly([1],p)
    for nm,body in sorted(ledger.items()):
     for i,ps in enumerate(packs(body,420)):
      q=prod([f for f,z in ps],start=nmod_poly([1],p));M*=q;rec['s'+str(slot)+nm+str(i)+'v'+str(v)+'At'+str(p)]=(p,vec(q,crt(q,ps)))
    assert sf==M
 emit(ROOT/'receipts.json',json.dumps(rec,sort_keys=True,separators=(',',':'))+'\n');emit(ROOT/'height-primes.json',json.dumps(height,sort_keys=True,separators=(',',':'))+'\n');build(height,rec)
if __name__=='__main__':main()
