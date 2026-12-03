"""Exact internal Bézout arithmetic for the two original, unsaturated donor sextics."""
from pathlib import Path
import argparse,gzip,json,sys,hashlib
from functools import reduce
from operator import add
def generate(repo,src,d,out):
 lib=repo/'ai-generated/research/sdirk-eight-depth-seven-d7-signed-zero-four-moments-native'
 sys.path.insert(0,str(lib))
 from four_field_circuit import Context,Q
 C=Context(repo,d,True,src)
 n=C.ns='BlindBez'+str(d);C.prefix='SDIRK8'+n
 C.imports=['SexticDonorBezout','GradedFourMomentScalarHelpers']
 data=repo/'ai-generated/research/sdirk-eight-depth-seven-undetected-two-donor-products/original-witness.json.gz'
 raw=gzip.decompress(data.read_bytes())
 assert hashlib.sha256(raw).hexdigest()=='8745c7d48ab83519d7322b6ded4b46fd78424220feb8eb25a7d611df3832ae94'
 r=next(r for r in json.loads(raw) if r['d']==d)
 rec=lambda v:C.E(Q(v[1])/v[0],Q(v[2])/v[0])
 banks={}
 for fn,pfx,nc in [('P','a',7),('reflect','b',7),('left','l',6),('right','r',6)]:
  assert len(r[fn])==nc
  banks[pfx]=[C.stored(pfx+str(i),rec(v)) for i,v in enumerate(r[fn])]
 for k in range(12):
  terms=[banks[a][k-i]*banks[b][i] for a,b in [('a','l'),('b','r')] for i in range(6) if 0<=k-i<7]
  C.pay('bez'+str(k),reduce(add,terms),C.integer(int(k==0)))
 s='open SexticDonorBezout\n\n'
 for c in 'ablr':
  s+='def '+c.upper()+' (g z : K) : ℕ→K\n'+''.join(f'  | {i}=>val {v.raw} g z\n' for i,v in enumerate(banks[c]))+'  | _=>0\n\n'
 s+='theorem original_certificate (g z : K) (p : Point cs g z) :\n    SexticDonorBezout.Certificate (A g z) (B g z) (L g z) (R g z) := by\n'
 s+='  refine ⟨'+','.join(['?_']*12)+'⟩\n'
 for i in range(12):
  c=int(i==0);s+=f'  · change s_bez{i} g z={c}\n    exact (h_bez{i} g z p).symm.trans ({"one" if c else "zero"}_atom g z)\n'
 s+='''\ntheorem no_shared_root (g z : K) (p : Point cs g z) (t : K)
    (ha : sextic (A g z) t=0) (hb : sextic (B g z) t=0) : False :=
  SexticDonorBezout.no_common _ _ _ _ (original_certificate g z p) t ha hb
'''
 C.sems.append(('NoCommon',s));last=C.emit(out,per=2)
 print(d,'original full Bezout coefficients,',len(C.decls),'elements,',len(C.stats),'signed checks,',max(C.stats),'maximal window;',last)
if __name__=='__main__':
 a=argparse.ArgumentParser();a.add_argument('--repo',type=Path,required=True);a.add_argument('--emit',type=Path,required=True);a.add_argument('--degree',type=int,choices=(7,28),required=True);ar=a.parse_args()
 generate(ar.repo,ar.repo/'ai-generated/lean/RKCert/ReviewedNative',ar.degree,ar.emit)
