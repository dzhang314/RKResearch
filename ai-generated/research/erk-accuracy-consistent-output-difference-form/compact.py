"""Losslessly reference identical already-published error magnitudes."""
import argparse,json,gzip,hashlib
from pathlib import Path
P=argparse.ArgumentParser();P.add_argument('--repo',type=Path,required=True);P.add_argument('--balanced',type=Path)
P.add_argument('--restore',action='store_true');a=P.parse_args();R=a.repo
B=a.balanced or R/'erk-accuracy-consistency-preserving-rounding'
def read(p):return json.load(gzip.open(p,'rt'))
def wr(p,x):
 with gzip.GzipFile(p,'wb',mtime=0)as f:f.write(json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False).encode())
def digest(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
H=json.load(open('input-hashes.json'));OLD={};BR={}
for d,f in [
 ('erk-accuracy-geometric-continuum-holdout','observations.json.gz'),
 ('erk-accuracy-external-exact-high-orders','observations.json.gz'),
 ('erk-accuracy-he-huang-qd-exact-reconstruction','qd-observations.json.gz'),
 ('erk-accuracy-feagin-exact-reconstruction','observations.json.gz'),
 ('erk-accuracy-hairer-ono-curtis-exact-reconstruction','observations.json.gz'),
 ('erk-accuracy-baker-exact-reconstruction','observations.json.gz'),
 ('erk11-min17-accuracy-stability','observations.json.gz'),
 ('erk12-current-upper20-accuracy-stability','observations.json.gz')]:
 p=R/d/f;assert digest(p)==H[d+'/'+f]
 for m in read(p):
  for v in m['observations']:
   k={'classical':'RK4','three-eighths':'3/8','HeHuangQD4':'RK4'}.get(v['method'],v['method'])
   OLD[m['id'],k,v['state'],v['step']]=v['format']
p=B/'observations.json.gz';assert digest(p)==H['erk-accuracy-consistency-preserving-rounding/observations.json.gz']
for m in read(p):
 for z in m['rows']:BR[m['id'],z['method'],z['state'],z['step'],z['bits']]=z['channels']
def convert(F,restore):
 n=alln=0
 for m in F:
  for z in m['rows']:
   key=m['id'],z['method'],z['state'],z['step'];q=z['bits']
   a=OLD.get(key,{}).get(str(q),{});b=BR.get((*key,q),{})
   for c,V in z['channels'].items():
    for v in ('direct','balanced'):
     if v not in V:continue
     alln+=1
     # Deterministic reference precedence: exact value in the archived
     # matched balanced packet, then original baseline for direct.
     h=b[c][v=='balanced']if c in b else a.get(c)if v=='direct'else None
     if restore:
      if V[v]is None:assert h is not None;V[v]=h;n+=1
     else:
      if h is not None and h==V[v]:V[v]=None;n+=1
 return n,alln
full='observations.json.gz';small='observations-compacted.json.gz';ind='compact-index.json'
if a.restore:
 F=read(small);J=json.load(open(ind));assert digest(small)==J['compressedArchiveSha256']
 n,total=convert(F,True);assert (n,total)==(J['referencedMagnitudes'],J['totalBaselineAndBalancedMagnitudes'])
 wr(full,F);assert digest(full)==J['restoredObservationsSha256']
 print('Restored exact full observations hash',digest(full),flush=True)
else:
 F=read(full);n,total=convert(F,False);wr(small,F);n1,t1=convert(F,True)
 assert (n,total)==(n1,t1) and F==read(full)
 J={'referencedMagnitudes':n,'totalBaselineAndBalancedMagnitudes':total,
    'restoredObservationsSha256':digest(full),'compressedArchiveSha256':digest(small),
    'nullEncoding':'A null direct/balanced channel is replaced by its exactly-identical archived quantity (balanced packet first; original baseline second for direct). No measured zero or invalid channel encoded by null.'}
 Path(ind).write_text(json.dumps(J,sort_keys=True,indent=1)+'\n')
 print('Removed duplicated values',n,'of',total,'with exact round-trip restoration.',flush=True)
