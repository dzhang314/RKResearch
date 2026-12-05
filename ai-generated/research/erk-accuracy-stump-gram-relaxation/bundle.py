"""Compact witnesses: exact sign cases, numerical certificates p<=7, primal-only p8."""
from core import *
from exact import *
from sign_gram import verify_sign_gram
from quartet import verify_quartet
from gap_control import verify as verify_gap
from gram import scalar_lower
import argparse,time
P=gzread(BASE/'profiles.json.gz')
SIGN=json.loads((BASE/'sign-certificates.json').read_text())
PACK=gzread(BASE/'quartet-certificates.json.gz')
SIG5=json.loads((BASE/'grade5-signs.json').read_text())
def build():
 C={}
 for k,z in P['profiles'].items():
  if k in SIGN:continue
  r=gzread(BASE/('cert-'+k+'.json.gz'));assert not r['analytic']
  if z['grade']<=8:C[k]=r
  else:
   # No informative full dual certificate at grade9; use positive primal
   # lower bound and independently verified sparse packing upper bound.
   keys=('grade','gridBits','objectiveInteger','exactL1','objectiveL1Difference','primalUpperTriangles','primalShift','primalDivisor')
   C[k]={'profile':k,'primalOnly':True,'solver':r['solver'],'certificate':{a:r['certificate'][a]for a in keys},
       'priorLowerReceipt':{a:r['result'][a]for a in ('normalizedSquaredLowerRounded','normalizedLowerExactObjective','normalizedLowerFloat')}}
 gzwrite(BASE/'sdp-certificates.json.gz',C)
def sqrt_interval(x):
 with G.context(precision=160,round=G.RoundDown):a=Q(G.sqrt(G.mpfr(x)))
 with G.context(precision=160,round=G.RoundUp):b=Q(G.sqrt(G.mpfr(x)))
 return a,b
def verify(estimate=False):
 C=gzread(BASE/'sdp-certificates.json.gz');out={};st=time.monotonic()
 assert set(P['profiles'])==set(C)|set(SIGN) and not set(C)&set(SIGN)
 for k,z in P['profiles'].items():
  n=z['grade'];e=list(map(Q,z['coefficients']));assert sum(map(abs,e))==1
  s=scalar_lower(e,n);assert str(s)==z['scalarLower']
  q=verify_quartet(e,n,PACK[k]);assert q==PACK[k]['result']
  low=s;high=Q(q['normalizedUpperExact']);analytic=None;solver=None;reason='exact primal and dual'
  if k in SIGN:
   assert verify_sign_gram(n,e,SIGN[k]['signs']);low=high=Q(1);analytic='rank-one sign Gram';reason=analytic
  else:
   r=C[k];solver=r['solver']
   if r.get('primalOnly'):
    v=r['priorLowerReceipt']if estimate else verify_primal_only(n,e,r['certificate'])
    assert v==r['priorLowerReceipt']
    low=max(low,Q(v['normalizedLowerExactObjective']));reason='exact feasible primal, sparse packing upper'
   else:
    v=verify_cert(n,e,r['certificate']);assert v==r['result']
    low=max(low,Q(v['normalizedLowerExactObjective']));high=min(high,Q(v['normalizedUpperExactObjective']))
  K=[r for r in P['methods']if r['profile']==k and 'expectedNormalizedSquared'in r]
  if K:
   x=Q(K[0]['expectedNormalizedSquared']);assert low**2<=x<=high**2
   # Analytic special-case theorem determines both SDP and true Hilbert value.
   a,b=sqrt_interval(x);low=max(low,a);high=min(high,b);analytic='exact manufactured theorem'
  assert low<=high
  euclid='not determined'
  if n<=4 or s==1 or (n==5 and SIG5['normalizedFrozenProfiles'][k]['classification']=='exact-saturating'):euclid='exact L1'
  elif n==5 and SIG5['normalizedFrozenProfiles'][k]['classification']=='strictly-below-L1':euclid='strictly below L1 by full-support theorem'
  if K:euclid='exact manufactured theorem'
  out[k]={'grade':n,'normalizedLower':str(low),'normalizedUpper':str(high),'lowerFloat':float(low),'upperFloat':float(high),
      'relativeIntervalWidth':float((high-low)/max(low,Q(1,10**60))),
      'scalarLower':str(s),'packingLower':q['normalizedLowerForOptimalPackingBound'],'packingUpper':q['normalizedUpperExact'],
      'packingWidth':q['packingIntervalWidth'],'reason':reason,'analytic':analytic,'trueEuclidean':euclid,'solver':solver}
  print(k,n,reason,float(low),float(high),'elapsed',round(time.monotonic()-st,2),flush=True)
 r=json.loads((BASE/'gap-control.json').read_text());assert verify_gap(r)==r['verification']
 gzwrite(BASE/'certified-scores.json.gz',out)
 print('all profiles verified',len(out),'max packing width',max(v['packingWidth']for v in out.values()))
def main():
 p=argparse.ArgumentParser();p.add_argument('--build',action='store_true');p.add_argument('--estimate',action='store_true');a=p.parse_args()
 if a.build:build()
 verify(a.estimate)
if __name__=='__main__':main()
