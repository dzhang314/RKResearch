"""Lift finite terminal centers using ONLY low original guard pairs; test their exact vanishing."""
import no_implicit_scalars
from pathlib import Path
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-quadratic-coprime-mixed-quartic-star-gap-arithmetic-early-finite'))
from blowups import *
from field_utils import source_guards
gu={1:('FC','T2'),13:('tY','Tt'),14:('tAB','Tt'),15:('ts','Tt'),17:('B0','B1'),18:('Tt','St'),19:('z','Ht'),21:('t+1','T2'),24:('B0','FC'),25:('B1','FC'),27:('z','e')}
def getcenter(idx,n,gs,save=True):
 path=cache('arith-real-source-center'+str(idx)+'.gz')
 if path.exists():
  with gzip.open(path,'rb') as io:q=pickle.load(io)
  return [U([R(a,b) for a,b in co]) for co in q]
 left,right=gu[idx];e=NF(n);F,G=e.tr(oldg(gs[left],n)),e.tr(oldg(gs[right],n));print('two true source center parents',idx,left,right,len(F)-1,len(G)-1,flush=True)
 q=e.gcd(F,G);print('true source centers',idx,n.degree(),'grade',len(q)-1,flush=True)
 if save:
  with gzip.open(path,'wb') as io:pickle.dump([[(int(x.p),int(x.q)) for x in co.coeffs()] for co in q],io)
 return q
