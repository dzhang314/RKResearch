from other_early import *
from residue_regular import pres
import verify as core
part='starGapEarlyFinal';core.MODS[part]='SDIRK8CoprimeQuarticStarGapClosed'
packet=lru_cache(None)(base)
def rows(_,alt=False):
 from sympy import sqrt_mod
 p=65521 if alt else 65537
 for i in (4,2):
  sources,cs=packet(i)
  for V in ([int(sqrt_mod(2,p)),-int(sqrt_mod(2,p))] if i==2 else [0]):
   pres(i,p,V);h,jj=final_other(i,sources,cs,p,V);assert h.degree()==0
   for q in jj:yield p,*q
core.rows=rows
if __name__=='__main__':os.environ['RK8_PART']=part;core.main()
