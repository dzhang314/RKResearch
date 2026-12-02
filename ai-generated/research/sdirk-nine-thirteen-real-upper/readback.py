"""Verify the archived coefficients directly: no discovery equations, signed data or rank assumptions."""
from pathlib import Path
import gzip,json,sys
from base import Block,D8,C3,P
from tower import F,q,decode
from verify import check
def load():
 j=json.loads(gzip.decompress(Path(__file__).resolve().with_name('tableau.json.gz').read_bytes()));assert j['field']==[D8,C3]
 b=[Block(F,*[decode(s)for s in a])for a in j['clock_blocks']];assert [e.dim for e in b]==[1,2,2,1,2,2,2,1];N=[[decode(t)for t in r]for r in j['N']];B=[[decode(t)for t in r]for r in j['b']];s=0
 for b0 in b:
  assert all(N[i][j].is_zero()for i in range(s,s+b0.dim)for j in range(s,13));s+=b0.dim
 assert len(N)==len(N[0])==13 and [len(r)for r in B]==[e.dim for e in b]
 return b,N,B
if __name__=='__main__':
 from time import monotonic
 start=monotonic();b,N,B=load();print('archived strict order: eight blocks, all 13 rows; archive load complete',flush=True);check(b,N,B,F(1)/(7*q+2));print('all 486 rooted trees have exact residual zero in Q(q,z)',flush=True)
