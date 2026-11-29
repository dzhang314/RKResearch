from whole_fifth import *
from residue_regular import pres
import verify as core
part='arithmeticfifthclosed';core.MODS[part]='SDIRK8CoprimeQuarticStarGapArithmeticFifthClosed'
packet=lru_cache(None)(own)
def rows(_,alt=False):
 p=65521 if alt else 65537
 pres(5,p,0);src,coll=packet();h,rr=final(src,coll,p);assert h.degree()==0
 for a in rr:yield p,*a
core.rows=rows
if __name__=='__main__':os.environ['RK8_PART']=part;core.main()
