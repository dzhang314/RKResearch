"""Compact local scores, family and subtype weighted; never pool different orders or scale units."""
import json,gzip,statistics as st,hashlib,math
from pathlib import Path
from collections import defaultdict,Counter
import numpy as np
from scipy.stats import rankdata
BASE=Path(__file__).resolve().parent
catalog=json.loads((BASE/'catalog.json').read_text())
for c in (BASE.parent,BASE.parent/'erk-accuracy-measures-high-order-trajectory'):
    if (c/'scores.json').is_file():met=json.loads((c/'scores.json').read_text());break
allr={};refs={};tall=Counter();files=hashlib.sha256()
for sp in catalog:
    file=BASE/'cache'/(sp['id']+'.json.gz');raw=gzip.decompress(file.read_bytes());rows,ref,hits,fails=json.loads(raw)
    files.update(sp['id'].encode()+b'\0'+raw+b'\0');allr[sp['id']]=rows
    refs[sp['id']]={'independent_ref_max':max(x[2] for x in ref),'DOP853_max':max(x[3] for x in ref),'max_sub':max(x[4] for x in ref),'n':len(rows),'near_reference_floor':len(hits),'nonfinite':len(fails)};tall.update({'all':len(rows),'hits':len(hits),'nonfinite':len(fails)})
def corr(a,b):
    if len(set(a))<2 or len(set(b))<2:return None
    return float(np.corrcoef(rankdata(a),rankdata(b))[0,1])
def gd(x):return float(format(x,'.9g'))
# Full dataset is replayable; retain comparison errors by named structure/method/precision and scores stratified by subtype.
ag=[];out={}
metrics={5:['treeL2','treeLinf','relativeTreeLinf','chainError','branchedL2'],6:['roundedConsistency{q}','roundedOrder2{q}','sumB'],8:['sumB','absolutePathMajorant']}
for sp in catalog:
    buf=defaultdict(list)
    for row in allr[sp['id']]:buf[(row[1],row[4])].append(row)
    for (m,q),rr in sorted(buf.items()):ag.append([sp['id'],m,q,len(rr),*[gd(st.median(row[i] for row in rr)) for i in [5,6,7,8,9]]])
def science(sp):return sp['id'] not in ('ramanless-lossy-dimer','goodwin-wage-employment')
for p in (5,6,7,8):
    for only in (False,True):
        ms={k for k,s in met.items() if s['order']==p and (not only or s['group']=='published')}
        if len(ms)<4:continue
        for idx,cands in metrics.items():
            for md in cands:
                groups=defaultdict(lambda:defaultdict(list));svals={};cnt=0
                for sp in catalog:
                    if not science(sp):continue
                    levels=defaultdict(list)
                    for rr in allr[sp['id']]:
                        id,m,g,d,q,*_=rr
                        if m not in ms or (idx==5 and (q!=53 or rr[10])):continue
                        levels[g,d,q].append((met[m][md.replace('{q}',str(q))],rr[idx]))
                    rs=[v for comp in levels.values() if len(comp)==len(ms) and (v:=corr(*zip(*comp))) is not None];cnt+=len(rs)
                    if rs:svals[sp['id']]=st.median(rs);groups[sp.get('broad_domain',sp['domain'])][sp['subtype']].append(svals[sp['id']])
                ds={k:st.mean(st.mean(x) for x in v.values()) for k,v in groups.items()}
                out[f"{p}/{'published' if only else 'all'}/{['trunc','coeff','init','arith'][idx-5]}/{md}"]={'domain_balanced_rho':gd(st.mean(ds.values())) if ds else None,'domains':len(ds),'full_comparison_cells':cnt,'domain_rho':{k:gd(z) for k,z in ds.items()},'structure_rho':{k:gd(z) for k,z in svals.items()}}
res={'columns':['id','method','bits','n_successful_local','median_trunc','median_coeff','median_initial','median_arithmetic','median_total'],'data':ag,'reference_checks':refs,'raw_per_model_stream_sha256':files.hexdigest(),'number_of_rows':tall['all'],'near_reference_floor':tall['hits'],'nonfinite':tall['nonfinite']}
def save(k,v):
    with gzip.GzipFile(BASE/k,'wb',mtime=0) as ff:ff.write(json.dumps(v,separators=(',',':')).encode())
save('aggregates.json.gz',res);save('score-validation.json.gz',out)
for k,v in out.items():
    if k.startswith('5/') or k.endswith('/relativeTreeLinf'):print(k,v['domain_balanced_rho'],v['domains'],v['full_comparison_cells'])
print('total',dict(tall),'stream SHA',files.hexdigest())
