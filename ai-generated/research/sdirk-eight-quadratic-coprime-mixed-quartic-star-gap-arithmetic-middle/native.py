import os
from local import *
import verify as core
part='arithmeticmiddle';core.MODS[part]='SDIRK8CoprimeQuarticStarGapArithmeticMiddle'
def rows(unused,alt=False):
 p=65521 if alt else 65537
 for tag,n,w in main(p):yield p,tag,n,w
 p=3001 if alt else 1129
 for tag,n,w in rankrows(p,('a',)):yield p,tag,n,w
core.rows=rows
if __name__=='__main__':
 os.environ['RK8_PART']=part
 core.main()
