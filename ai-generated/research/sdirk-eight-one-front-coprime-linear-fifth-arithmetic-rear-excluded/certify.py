from outer import *
from fibers import run
from pathlib import Path
import sys,json,hashlib
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'sdirk-eight-undetected-five-active-ordinary-fourth-sixth-eighth'))
from receipt import vec,emit,crt
from stock_source import build
def main():
 rr,pi,c,r,j,ps=outer();rec={}
 for p,vs in ((20353,(2922,17431)),(28921,(6095,22826))):
  for v in vs:
   assert 2*v*v%p==1;B,bs,G,gs=run(p,v,rr,pi,c,r,j);nm='v'+str(v)+'At'+str(p);rec[nm+'FalseFifth']=(p,vec(B,crt(B,bs)))
   # Coverage is the exact product of coprime irreducibles; small kernel gates avoid oversized builds.
   groups=[];part=[];dg=0
   for ft,z in sorted(gs,key=lambda t:(t[0].degree(),list(map(int,t[0].coeffs())))):
    if dg+ft.degree()>410 and part:groups.append(part);part=[];dg=0
    part.append((ft,z));dg+=ft.degree()
   if part:groups.append(part)
   prod=nmod_poly([1],p)
   for n,part in enumerate(groups):
    unit=nmod_poly([1],p)
    for ft,z in part:unit*=ft
    assert unit.degree()<=410;prod*=unit;rec[nm+'Block'+str(n)]=(p,vec(unit,crt(unit,part)))
   assert prod==G
 emit(ROOT/'receipts.json',json.dumps(rec,sort_keys=True,separators=(',',':'))+'\n');emit(ROOT/'height-primes.json',json.dumps(ps,sort_keys=True,separators=(',',':'))+'\n');build(ps,rec)
if __name__=='__main__':main()
