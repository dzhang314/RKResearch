"""Write explicit decimal rationals with a rigorously checked absolute error bound."""
from finish import build
from certify import Q,U,run
from pathlib import Path
import json
def main():
 box=run();A,b,_,_=build(box,Q);c=[sum(a,Q(0))for a in A];P=35;K=10**P
 def rounded(x):
  v=((x.lo+x.hi)*K+U)//(2*U)
  assert max(abs(x.lo*K-v*U),abs(x.hi*K-v*U))<U
  s=str(abs(v)).rjust(P+1,'0');return ('-' if v<0 else '')+s[:-P]+'.'+s[-P:]
 data={'decimal_digits':P,'strict_absolute_error':'1e-35','A':[[rounded(x)for x in row]for row in A],'b':[rounded(x)for x in b],'c':[rounded(x)for x in c]}
 dest=Path(__file__).with_name('tableau.json');out=json.dumps(data,indent=2)+'\n'
 import sys
 if '--write' in sys.argv:dest.write_text(out)
 else:assert dest.read_text()==out
 print('all 136 strict A entries, 17 weights and 17 clocks lie within 10^-35 of tableau.json literals.')
if __name__=='__main__':main()
