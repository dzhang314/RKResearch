from paths import home,src,st
from signed import cut
from head import head
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
import sys,subprocess
def secondary():
 for fol,sc in (('arithmetic-lost-fifth-slope-closed','check_lost_fifth_slope.py'),('arithmetic-early-rank-closed','check_arithmetic_early_rank.py'),('arithmetic-total-multiplier-loss-closed','check_total_closed.py'),('arithmetic-regular-finite','check_pencil_drop.py')):
  subprocess.check_output([sys.executable,'-Bu',sc],cwd=src(fol),text=True);print('exact head-only exception passed:',fol,sc,flush=True)
if __name__=='__main__':
 secondary();s=spec_from_file_location('starReceipt',st/'certify.py');f=module_from_spec(s);s.loader.exec_module(f)
 allr=[]
 for de,hr,ans in head(cut,*sys.argv[1:]):
  print('arithmetic',de,'continued mark unit',hr,'rear/degree/xidegree/resultant-norm',ans,flush=True)
  for row in ans:allr.append(('arithmetic',de,*row))
 assert len(allr)==16 and sum(v[1]*v[3] for v in allr)==3745
 f.receipt(allr,'SDIRK8AffineQuinticSharedSixthArithmetic',home)
