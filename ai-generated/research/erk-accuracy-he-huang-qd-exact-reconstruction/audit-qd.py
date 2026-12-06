"""Independent all-tree exact verification, using published external audit library."""
from qd import *
from audit import audit
from replay import check
from core import gzread
from profiles import compute
def main():
 ap=argparse.ArgumentParser();ap.add_argument('p',nargs='*',type=int,default=[4,6,8,10,12]);a=ap.parse_args()
 T=json.load(open('qd-exact-tables.json'));P={};R={};I={};S={}
 for key,z in T.items():
  p=z['order']
  if p not in a.p:continue
  # For p12 retain one higher grade, enough to establish strict order and
  # principal profile; two-grade application predictions use power series.
  x,y=audit(key,z,p<=10);P[key]=x;R[key]=y
  print(key,'exact all-tree',[(n,q['formalNonzero'],q['treeCount'])for n,q in x['gradeChecks'].items()],flush=True)
  I[key]=check(z,x,y);print(key,'independent primitive-element replay passed',flush=True)
  # qd's exact classical order p and chain p+1 residual=-1; R is exactly
  # the truncated exponential (may contain zero coefficients beyond p).
  f,T0=load(z);A,b=T0
  u=(f.one,)*len(b)
  for n in range(1,p+2):
   w=f.dot(b,u)
   assert w==f.const(Q(1,math.factorial(n)))if n<=p else w==f.zero
   u=tuple(f.dot(r,u)for r in A)
  assert not any(any(x)for x in u)
  S[key]=compute(z,y,x)
  dump('qd-audit.json',P);dump('qd-independent-replay.json',I);gzwrite('qd-residuals.json.gz',R);gzwrite('qd-scores.json.gz',S)
if __name__=='__main__':main()
