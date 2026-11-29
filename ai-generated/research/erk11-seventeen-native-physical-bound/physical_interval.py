from pathlib import Path
import json,sys
from physical_gen import *
from trace_numeric import I,trace
import trace_numeric as T
_,cen,M0=trace(192,90)
T.U=U=1<<192;rad=1<<(192-122)
rows=[]
for k,l,r in encoded:
 if k==0:z=I.rat(*const[l])
 elif k==1:z=I(cen[l]-rad,cen[l]+rad)
 elif k==2:z=rows[l]+rows[r]
 elif k==3:z=-rows[l]
 elif k==4:z=rows[l]*rows[r]
 elif k==5:z=rows[l].inv()
 rows.append(z)
d=rows[mapvals['twelfth']]
print('narrow-box twelfth bush',d.l/U,d.h/U,'zero excluded with',sum(k==5 for k,l,r in encoded),'separated inverses.')
