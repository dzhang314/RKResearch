#!/usr/bin/env python3
"""Replay verification against separately frozen per-model row hashes."""
from pathlib import Path
import argparse,collections,gzip,hashlib,json
P=Path(__file__).resolve().parent
def sha(x):return hashlib.sha256(x).hexdigest()
def canonical(x):return (json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()
def read(p):return gzip.decompress(Path(p).read_bytes())
def main():
 a=argparse.ArgumentParser();a.add_argument('--primary',nargs='+',required=True);a.add_argument('--posterior',required=True);x=a.parse_args()
 expected=json.loads((P/'expected-primary.json').read_text());q=json.loads((P/'expected-posterior.json').read_text())
 rows=collections.defaultdict(list);checks=collections.Counter()
 for f in x.primary:
  d=json.loads(read(f));checks.update(d['summary']['checks'])
  for r in d['records']:rows[r['id']].append(r)
 assert set(rows)==set(expected['models'])
 for k,v in rows.items():
  z=expected['models'][k];assert len(v)==z['rows'];assert sha(canonical(v))==z['SHA256'],k
 assert sum(map(len,rows.values()))==expected['rows']
 assert dict(checks)==expected['checks']
 d=read(x.posterior);assert sha(d)==q['rawSHA256']
 assert json.loads(d)['summary']==q['summary']
 print('PASS: all',expected['rows'],'primary records, every independent model hash and posterior replay')
if __name__=='__main__':main()
