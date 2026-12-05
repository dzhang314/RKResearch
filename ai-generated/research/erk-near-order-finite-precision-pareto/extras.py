"""Compact independent half-state sensitivity, coefficient/error frontier, curve receipt."""
from analyze import *
def main():
 C,_,_=setup();O={};d=D['discovery'];h=D['holdout'];curves=[]
 for f,N0 in D['groups'].items():
  X=[]
  for q,j,p in itertools.product(QPS,range(3),POL):
   for k in (0,1):
    def E(n,models,half=None):
     return avg({m:val(C[m,j,n],p,q,2,k,half)for m in models},models)
    # Choose on discovery half A; assess only holdout half B, and vice versa.
    keys=[]
    for s in (0,1):
     a={n:E(n,d,s)for n in N0};b={n:E(n,h,1-s)for n in N0}
     n=choose(a);ref=choose(b);keys.append({'selected':n,'heldoutOracle':ref,'log2Regret':b[n]-b[ref]})
    # Exact finite grid Pareto in intended coefficient cap and heldout RMS.
    pts=sorted([(ALG[n]['intended']['maxCoefficient'],E(n,h),n)for n in N0])
    best=float('inf');front=[]
    for u,v,n in pts:
     if v<best-1e-12:front.append(n);best=v
    X.append({'q':q,'step':j,'policy':p,'output':k,'crossedHalves':keys,'coefficientVsErrorPareto':front})
  O[f]={'rows':X,'incrementHalfRegretQ10MedianQ90':{
      p:quant([s['log2Regret']for a in X if a['policy']==p and a['output']==0 for s in a['crossedHalves']])for p in POL},
      'IEEE16NecessaryStorageOverflowCount':sum(fmt(n,11,'raw')['maxCoefficient']>65504 for n in N0)}
 # Auditable representative complete curves, not another independent experiment.
 # All three step scales and q24/53/113 on two frozen heldout problems + affine control.
 for m,j,q in itertools.product(('coupled-modal-beam','cattaneo-thermal-flux-memory','ou-second-moment'),range(3),(24,53,113)):
  for n in N:
   z=C[m,j,n];p=[a for a in z['formats'][str(q)]]
   curves.append([m,j,q,n,z['ideal']['all'],{k:z['formats'][str(q)][k]['all']for k in p}])
 gzwrite(BASE/'extras.json.gz',O);gzwrite(BASE/'selected-curves.json.gz',{'tupleFields':['model','step','q','method','idealLog2RMS','formatChannelsLog2RMS'],'rows':curves})
 print('Crossed half-state validation:',{f:z['incrementHalfRegretQ10MedianQ90']for f,z in O.items()},flush=True)
 print('Necessary binary16 coefficient overflow grid counts:',{f:z['IEEE16NecessaryStorageOverflowCount']for f,z in O.items()},flush=True)
if __name__=='__main__':main()
