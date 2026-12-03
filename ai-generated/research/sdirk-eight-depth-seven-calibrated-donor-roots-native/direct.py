"""Independent original normalized five-site fit on the two original clock presentations."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpq_poly as Q
import argparse,ast,contextlib,hashlib,io,re
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);p.add_argument('--sources',type=Path);a=p.parse_args()
 ai=a.repo.resolve()/'ai-generated';s=a.sources or ai/'lean/RKCert/ReviewedNative'
 q=SourceFileLoader('oldq',str(ai/'research/sdirk-eight-depth-seven-detected-double-ends-impossible/quadratics.py')).load_module()
 def extract(d,r,k):
  txt=(s/f'SDIRK8DonorFitD{d}{r}Data.lean').read_text()
  match=re.search(r'^def v_'+k+r' : Form:=atom ([0-9]+) (\[[-0-9,]*\]) (\[[-0-9,]*\])$',txt,re.M);assert match
  n=int(match[1])+1;return [Q(ast.literal_eval(match[2]))/n,Q(ast.literal_eval(match[3]))/n]
 for d in (7,28):
  with contextlib.redirect_stdout(io.StringIO()):M,A,B,C,x,y,F,R=q.run(d)
  base=Q(q.o.pol['d'+str(d)]);g=Q([0,1]);one=[Q(1),Q(0)];zero=[Q(0),Q(0)]
  # Always retain both coefficients; the original first clock polynomial
  # is quadratic at d7 and linear at d28.
  assert M[-1]==1 and len(M)==(3 if d==7 else 2)
  def red(v):
   v=list(v);v+=[Q()]*max(0,2-len(v))
   for i in range(len(v)-1,len(M)-2,-1):
    t=v[i]%base
    for j,row in enumerate(M):v[i-len(M)+1+j]-=t*row
   return [(v[i] if i<len(v) else Q())%base for i in range(2)]
  def times(u,v):return red([u[0]*v[0],u[0]*v[1]+u[1]*v[0],u[1]*v[1]])
  def add(u,v):return red([t+w for t,w in zip(u,v)])
  def sub(u,v):return red([t-w for t,w in zip(u,v)])
  paid=[]
  for r,(beta,quad) in zip('FR',(F,R)):
   rt=extract(d,r,'root');inv=extract(d,r,'rinv');leading=extract(d,r,'fq');iv=extract(d,r,'qinv')
   assert rt==red(rt) and times(rt,inv)==times(leading,iv)==one
   # Old fit uses dimensionless h=(c-g)/g and B/g².
   assert rt==times([g*g,Q(0)],red(beta)) and red(quad[0])==zero
   assert add(red(quad[1]),times(red(beta),red(quad[2])))==zero
   assert extract(d,r,'fc')==zero and add(extract(d,r,'fl'),times(rt,leading))==zero
   paid.append(rt)
   print(f'd{d} {r}: normalized independent fit and both original inverses exact; two distinct roots')
  zz=sub(one,red(y))
  def reflect(w):return add(red([w[0]]),times(red([w[1]]),zz))
  assert reflect(paid[0])==paid[1] and reflect(paid[1])==paid[0]
  assert (paid[0]==paid[1])==(d==28)
  print(f'd{d}: forward/signed roots interchanged by actual clock reflection; identical representatives:',paid[0]==paid[1])
