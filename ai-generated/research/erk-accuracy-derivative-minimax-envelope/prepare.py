"""Consolidate prior exact coefficients, model nodes and measured observations. No new solves."""
from core import *
def log(x):
 if not x:return None
 with G.context(precision=96):return float(G.log2(G.mpfr(x)))
def norm(v):return log(sum(map(abs,v))),None if not any(v)else log(sum(x*x for x in v))/2
def main():
 E=BASE.parent/'equal-polynomial-high';B=BASE.parent/'embedded-adaptive'
 K=REPO/'erk4-principal-minimizers-empirical/tables.json'
 panels={};manifest={};sources={}
 for label,F in [('matched-high',E),('embedded',B)]:
  T=gzread(F/'tableaux.json.gz')if label=='matched-high'else json.loads((F/'tableaux.json').read_text())
  M=json.loads((F/'models.json').read_text());D=json.loads((F/'design.json').read_text())
  fn='tableaux.json.gz'if label=='matched-high'else 'tableaux.json'
  filelist=[fn,'models.json','design.json']
  if label=='matched-high':
   O=[]
   for m in M:
    j=m['index'];n=f'obs-{j:02d}.json.gz';filelist.append(n);R=gzread(F/n)['rows']
    for name,rows in R.items():
     for r in rows:
      a,b=norm(tuple(map(Q,r['idealError'])))
      O.append({'model':m['id'],'method':name,'state':r['state'],'step':r['step'],'h':m['hs'][r['step']],
        'L1log2':a,'L2log2':b})
   Z={}
   for n,t in T.items():Z[n]={k:t[k]for k in ('A','b','p','pedigree','panel','kind','base')}
   panels[label]={'models':M,'tables':Z,'observations':O,'discovery':D['discovery'],'holdout':D['holdout'],'scope':'matched and original high order, separate mode'}
  else:
   Z={}
   for n,t in T.items():
    f=n.rsplit(' ',1)[0] # conservatively group common named designer
    for output,k in [('high','b'),('low','low')]:
     Z[n+'/'+output]=dict(A=t['A'],b=t[k],p=t['p']-(output=='low'),pedigree=f,kind=output,base=n,panel='published')
   O=[]
   for m in M:
    j=m['index'];n=f'local-{j:02d}.json.gz';filelist.append(n);R=gzread(F/n)['rows']
    for r in R:
     for output,k in [('high','idealHigh'),('low','idealLow')]:
      a=r[k];O.append({'model':m['id'],'method':r['method']+'/'+output,'state':r['state'],'step':r['step'],
        'h':m['localHs'][r['step']],'L1log2':None,'L2log2':None if a is None else a+.5*math.log2(m['physicalDimension'])})
   panels[label]={'models':M,'tables':Z,'observations':O,'discovery':D['discovery'],'holdout':D['holdout'],'scope':'published embedded outputs; no repeated ODE solves'}
  manifest[label]={n:sha(F/n)for n in filelist}
 z=json.loads(K.read_text())['methods'];S={}
 for n,t in z.items():
  A,b=t['tableau'];S[n]={'A':A,'b':b,'p':4,'pedigree':'four-stage order-four solution family','kind':'optimizer-panel','base':n,'panel':'algebraic optimum or classical control'}
 panels['p4-optima']={'models':panels['embedded']['models'],'tables':S,'observations':[],'discovery':panels['embedded']['discovery'],
                      'holdout':panels['embedded']['holdout'],'scope':'exact-principal-only comparison; rational reconstructions of certified algebraic optima'}
 manifest['p4-optima']={'erk4-principal-minimizers-empirical/tables.json':sha(K)}
 gzwrite(BASE/'panels.json.gz',panels);dump(BASE/'source-manifest.json',manifest)
 design={'panels':{k:{'methodCount':len(v['tables']),'modelCount':len(v['models']),'observations':len(v['observations']),'scope':v['scope']}for k,v in panels.items()},
  'exactScores':['conventional = (w-1/t!)/sym','raw = w-1/t!','relative = t!w-1','L1,L2,Linf each'],
  'bounds':'actual induced l1 derivative norm upper envelope; absolute derivative tensor recursion; actual individual tree vector triangle bound; exact signed principal',
  'statistics':'same-order log-ratio no-fit skill, independent pedigrees unless p4 special optimizer panel; equal domain, model, state, pair; affine excluded except explicit exact-zero counts; no new ODE solves or census count'}
 dump(BASE/'design.json',design)
 (BASE/'DESIGN.sha256').write_text(''.join(sha(BASE/n)+'  '+n+'\n'for n in ('panels.json.gz','source-manifest.json','design.json')))
 print(design['panels'])
if __name__=='__main__':main()
