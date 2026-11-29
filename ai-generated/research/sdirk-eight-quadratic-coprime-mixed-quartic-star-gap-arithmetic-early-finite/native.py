from sixclose_fast import *
import verify as core
part='arithmeticearlyfinite';core.MODS[part]='SDIRK8CoprimeQuarticStarGapArithmeticFiniteFibers'
def rows(_,alt=False):
 p=65521 if alt else 65537
 for i in (4,5,2):
  for a in pack(p,i):yield p,*a
core.rows=rows
if __name__=='__main__':os.environ['RK8_PART']=part;core.main()
