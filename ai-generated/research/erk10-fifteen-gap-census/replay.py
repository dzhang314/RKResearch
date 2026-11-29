#!/usr/bin/env python3
"""Check the full prime census using the prior generic integral decoder, not the C++ polynomial scout."""
from pathlib import Path
import sys,math,time,argparse
here=Path(__file__).resolve().parent
ap=argparse.ArgumentParser();ap.add_argument('--research',type=Path,default=here.parent)
ap.add_argument('--lo',type=int,default=211);ap.add_argument('--hi',type=int,default=104935)
ap.add_argument('--out-tableau',type=Path);a=ap.parse_args()
root=a.research;prev=root/'erk10-fifteen-bounded-regular-lifts/regular.py'
sys.argv=['-','--research',str(root)]
ns={'__file__':str(prev)};src=prev.read_text();exec(compile(src[:src.index('if arg.find:')],str(prev),'exec'),ns)
Z=ns['Z']
def rows(path):
 for s in path.read_text().splitlines():
  if s.strip()and not s.startswith('#'):yield list(map(int,s.split()))
sup={x[0]:x for x in rows(here/'supplement.tsv')};seeds=list(rows(here/'seeds.tsv'))
sieve=bytearray(b'\x01')*104936;sieve[0]=sieve[1]=0
for p in range(2,math.isqrt(104935)+1):
 if sieve[p]:sieve[p*p::p]=b'\x00'*len(sieve[p*p::p])
expected=[p for p in range(211,104936)if sieve[p]]
assert [x[0]for x in seeds]==expected and len(expected)==9972
use=0
for p,t,r,g,aa,u,n in seeds:
 if p<a.lo or p>a.hi:continue
 ns['M']=ns['p']=p
 if t<0:
  vals=sup[p];c,d,f,rr,gg,h,aaa,bb=vals[1:9];assert (r,g,aa,u,n)==(rr,gg,aaa,*vals[9:])
 else:
  c,d,f=p-2,-pow(2,-1,p)%p,(t-pow(9,-1,p))%p
  U=ns['outer'](Z(c),Z(f));h=(-int(U[2])-r-g)%p
  hp,_=ns['hpoly'](*map(Z,(c,d,f,r,g,h)));bb=(-int(hp[1])-aa)%p
 # The unscaled signed-moment reconstruction and Hensel step in verify_seed
 # check all three outer derivatives, both head derivatives and every actual pivot.
 k=[p,c,d,f,r,g,h,aa,bb];v=ns['verify_seed'](k)
 assert v['modulus']==p*p and n==v['bush_defect'] and u==n%p!=0
 if a.out_tableau:
  if a.lo!=a.hi:raise ValueError('choose one prime with --lo=--hi to write its full literal')
  import json;a.out_tableau.write_text(json.dumps(v,separators=(',',':'))+'\n')
 use+=1
print('prime census complete: 9972 consecutive primes from 211 through 104935; this shard rechecked',use,'p² complete physical arrays/guards and exact bush records; limits',a.lo,a.hi)
