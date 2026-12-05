"""State-output and finite precision diagnostics from already recorded local maps."""
from core import *
from analyze import rms,quant,safe
import collections,itertools
DES=json.loads((BASE/'design.json').read_text());TABS=gzread(BASE/'tableaux.json.gz')
M=json.loads((BASE/'models.json').read_text());QPS=(24,53,113)
def finite(x):return -math.inf if x is None else x
def count(z):return {'less':sum(v<0 for v in z),'same':sum(v==0 for v in z),'greater':sum(v>0 for v in z),'total':len(z)}
def main():
 cells={}
 for m in M:
  V=gzread(BASE/f'obs-{m["index"]:02d}.json.gz')['rows']
  for n,z in TABS.items():
   for j in range(3):
    rows=[v for v in V[n]if v['step']==j];assert len(rows)==4
    for k,channel in enumerate(('increment','state')):
     cell={'ideal':rms([finite(v['idealLog2Relative'][k])for v in rows]),
         'formats':{str(q):[rms([finite(v['format'][str(q)]['log2RelativeErrors'][l][k])for v in rows])for l in range(3)]for q in QPS}}
     cells[m['id'],j,n,channel]=cell
 out={}
 for ch in ('increment','state'):
  O={};out[ch]=O
  for p in DES['orders']:
   z={};O[str(p)]=z
   N=[n for n in DES['baseMethods']if TABS[n]['p']==p]
   for j in range(3):
    H={};z[str(j)]=H
    for label,models in [('all',DES['models']),('holdout',DES['holdout'])]:
     C=[(cells[m,j,n,ch],cells[m,j,n+'/matched',ch])for m in models for n in N]
     ideal=[b['ideal']-a['ideal']for a,b in C]
     D={'idealLog2Ratio':quant(ideal),'idealCounts':count(ideal),'format':{}}
     for q in QPS:
      key=str(q)
      diff=[b['formats'][key][2]-a['formats'][key][2]for a,b in C]
      E={'totalLog2Ratio':quant(diff),'totalCounts':count(diff),'channels':{}}
      for idx,nm in enumerate(('base','matched')):
       A=[a[idx]for a in C];u=[a['formats'][key][0]-a['ideal']for a in A];v=[a['formats'][key][1]-a['ideal']for a in A]
       E['channels'][nm]={'storageLog2ToIdeal':quant(u),'arithmeticLog2ToIdeal':quant(v),'storageCountExceedsIdeal':sum(t>0 for t in u),'arithmeticCountExceedsIdeal':sum(t>0 for t in v),'cells':len(A)}
      D['format'][key]=E
     H[label]=D
 gzwrite(BASE/'finite-summary.json.gz',out)
 gzwrite(BASE/'finite-cells.json.gz',{'fields':['model','step','method','channel','log2RMS'],'formatChannelOrder':['storage','arithmetic','total'],
  'rows':[[*k,{'ideal':safe(v['ideal']),'formats':{q:[safe(u)for u in a]for q,a in v['formats'].items()}}]for k,v in cells.items()]})
 for p in DES['orders']:
  a=out['state'][str(p)]['0']['holdout']
  print(p,'coarse state ratios (median)',2**a['idealLog2Ratio'][1],*[2**a['format'][str(q)]['totalLog2Ratio'][1]for q in QPS], 'median counts',[a['format'][str(q)]['totalCounts']for q in QPS])
 for q in QPS:
  a=[out['increment'][str(p)][str(j)]['holdout']['format'][str(q)]['channels']['matched']for p in DES['orders']for j in range(3)];print('matched held-out inc',q, sum(x['storageCountExceedsIdeal']for x in a), sum(x['arithmeticCountExceedsIdeal']for x in a),sum(x['cells']for x in a))
if __name__=='__main__':main()
