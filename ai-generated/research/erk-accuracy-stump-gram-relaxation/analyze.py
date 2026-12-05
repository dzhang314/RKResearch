"""Reuse exact-principal and finite-step observations, with interval-aware score comparison."""
from core import *
from collections import defaultdict
import itertools,argparse,numpy as np
P=gzread(BASE/'profiles.json.gz');S=gzread(BASE/'certified-scores.json.gz')
METHOD={(m['panel'],m['method']):m for m in P['methods']if m['panel']!='exact-control'}
def lg(x):
 with G.context(precision=128):return float(G.log2(G.mpfr(Q(x))))if Q(x)>0 else -math.inf
def score(m):
 z=S[m['profile']];l=lg(m['L1'])
 return {'stumpGram':(l+lg(z['normalizedLower']),l+lg(z['normalizedUpper'])),
  'quartetPacking':(l+lg(z['packingLower']),l+lg(z['packingUpper'])), 'scalarJet':(l+lg(z['scalarLower']),)*2}
def metrics(rows,key):
 W=sum(z['w']for z in rows);n=0;base=minerr=maxerr=miderr=ok=unknown=tie=total=0.;finite=0.
 for z in rows:
  y=z['actual'];a,b=z['prediction'][key];w=z['w']
  if math.isfinite(a)and math.isfinite(b)and math.isfinite(y):
   finite+=w;n+=1;base+=w*y*y
   minerr+=w*max(a-y,y-b,0.)**2;maxerr+=w*max(abs(a-y),abs(b-y))**2;miderr+=w*(y-(a+b)/2)**2
  if abs(y)<1e-12:continue
  total+=w
  if a>1e-12:ok+=w*int(y>0)
  elif b< -1e-12:ok+=w*int(y<0)
  elif abs(a)<=1e-12 and abs(b)<=1e-12:tie+=.5*w
  else:unknown+=w
 return {'logRatioSkillInterval':[1-maxerr/base,1-minerr/base]if base else None,
  'midpointSkill':1-miderr/base if base else None,'rankInterval':[(ok+tie)/total,(ok+tie+unknown)/total]if total else None,
  'uncertainRankWeight':unknown/total if total else None,'finitePairCount':n,'finiteCoverage':finite/W if W else None}
def main():
 a=argparse.ArgumentParser();a.add_argument('--source');q=a.parse_args()
 src=Path(q.source)if q.source else (BASE.parent/'norm-envelope'if (BASE.parent/'norm-envelope').exists()else BASE.parent/'erk-accuracy-derivative-minimax-envelope')
 f=src/'panels.json.gz';assert sha(f)==P['sourceSHA256'];Z=gzread(f)
 O={};manifest={'panels.json.gz':sha(f)}
 for name,z in Z.items():
  F=src/('bounds-'+name+'.json.gz');manifest[F.name]=sha(F);A=gzread(F);M={m['id']:m for m in z['models']};T=z['tables']
  V={(r['model'],r['state'],r['method']):r for r in A['rows']};obs={(r['model'],r['state'],r['method'],r['step']):r for r in z['observations']}
  H={};O[name]=H
  for mode in ('matched','uncorrected')if name=='matched-high'else ('all',):
   B={};H[mode]=B
   for p in sorted({r['order']for (panel,n),r in METHOD.items()if panel==name}):
    N=[n for n,t in T.items()if (name,n)in METHOD and t['p']==p and (mode=='all'or t['kind']==mode)]
    if len(N)<2:continue
    groups=defaultdict(list)
    for x,y in itertools.combinations(N,2):
     k=tuple(sorted((T[x]['pedigree'],T[y]['pedigree'])))
     if k[0]!=k[1]or name=='p4-optima':groups[k].append((x,y))
    if not groups:continue
    C={};B[str(p)]=C
    for label,models in [('discovery',z['discovery']),('holdout',z['holdout'])]:
     M0=[m for m in models if m!='ou-second-moment'];dm=Counter(M[m]['broad_domain']for m in M0);D0={};C[label]=D0
     for channel in ('principalL2','finiteFineL2'):
      if channel=='finiteFineL2'and not obs:continue
      rows=[]
      for m in M0:
       w0=1/(len(dm)*dm[M[m]['broad_domain']]*len(M[m]['frozenStates']))
       for i in range(len(M[m]['frozenStates'])):
        for pair,pairs in groups.items():
         for x,y in pairs:
          a,b=V[m,i,x],V[m,i,y]
          if channel=='principalL2':e,f=a[channel],b[channel]
          else:
           step=max(r['step']for r in z['observations'])
           e,f=obs[m,i,x,step]['L2log2'],obs[m,i,y,step]['L2log2']
          if e is None or f is None:continue
          mx,my=METHOD[name,x],METHOD[name,y];sa,sb=score(mx),score(my)
          pred={}
          for k,(lo,hi)in sa.items():
           l,u=sb[k]
           if mx['profile']==my['profile']:d=lg(mx['L1'])-lg(my['L1']);pred[k]=(d,d)
           else:pred[k]=(lo-u,hi-l)
          for k0 in ('conventional','raw','relative'):
           for j,k1 in enumerate(('L1','L2','Linf')):
            d=A['scores'][x][k0][j]-A['scores'][y][k0][j];pred[k0+k1]=(d,d)
          # Problem-conditioned signed principal contraction, not an intrinsic score.
          d=a['principalL2']-b['principalL2'];pred['signedPrincipal']=(d,d)
          rows.append({'w':w0/(len(groups)*len(pairs)),'actual':e-f,'prediction':pred})
      if rows:D0[channel]={k:metrics(rows,k)for k in rows[0]['prediction']}
    print(name,mode,p,'holdout', {k:(v['midpointSkill'],v['logRatioSkillInterval'],v['rankInterval'])for k,v in C['holdout']['principalL2'].items()if k in ('stumpGram','quartetPacking','conventionalL1','conventionalL2','relativeLinf')},flush=True)
 dump(BASE/'source-hashes.json',manifest);gzwrite(BASE/'empirical-summary.json.gz',O)
if __name__=='__main__':main()
