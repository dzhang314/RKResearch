"""Generate the 15 integer coefficient blocks from the explicit primitive Legendre cofactor."""
from contextlib import redirect_stdout
from io import StringIO
import hashlib,sys
from pathlib import Path
import legendre
d=Path(sys.argv[1])
with redirect_stdout(StringIO()):F=legendre.dict_(legendre.verify())
base='SDIRK8ValuationLegendre';ns='RKResearch.Certified.Graded.DepthNine.Legendre.Tensor'
def write(n,ims,body):
 (d/(base+n+'.lean')).write_text('module\n\n'+''.join('public import RKCert.ReviewedNative.'+im+'\n'for im in ims)+'\n@[expose] public section\nnamespace '+ns+'\nopen IntegerPolyRootReplay\n\n'+body+'\n\nend '+ns+'\n')
for k in range(15):
 q=[]
 for j in range(16-k):
  p=[F.get((i,j,k),0)for i in range(17)]
  while p and not p[-1]:p.pop()
  q.append('['+','.join(map(str,p))+']')
 write('P%02d'%k,['IntegerPolyRootReplay'],'def q%d : List ZP :=\n  ['%k+',\n   '.join(q)+']')
write('Tensor',[base+'P%02d'%k for k in range(15)],'def coefficients : List (List ZP) := ['+','.join('q%d'%k for k in range(15))+']')
