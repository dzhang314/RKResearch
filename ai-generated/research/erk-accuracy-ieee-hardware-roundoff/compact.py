#!/usr/bin/env python3
"""Keep exactly the local statistics needed by analyze.py, not duplicate raw outputs."""
from common import *
import gzip
def main():
    for fmt in FORMATS:
        with gzip.open(BASE/f'local{fmt}-cells.json.gz','rt')as f:z=json.load(f)
        def stat(s):return {k:s[k]for k in ('rms','bias','unresolved')}
        def half(s):return {'channels':[{'rms':x['rms']}for x in s['channels']],
                            'staticRMS':s['staticRMS'],'predictedRMS':s['predictedRMS']}
        rows=[]
        for a in z['cells']:
            o={k:a[k]for k in ('model','method','step','N')}
            o['coefficient']=[stat(x)for x in a['coefficient']]
            o['policies']=[]
            for p in a['policies']:
                w={k:p[k]for k in ('staticRMS','predictedRMS','compareSeparate','bitChange')}
                w['channels']=[stat(x)for x in p['channels']];w['halves']=[half(h)for h in p['halves']]
                o['policies'].append(w)
            rows.append(o)
        with gzip.GzipFile(BASE/f'compact{fmt}-cells.json.gz','wb',mtime=0)as f:f.write(json.dumps({'report':z['report'],'cells':rows},separators=(',',':'),sort_keys=True,allow_nan=False).encode())
if __name__=='__main__':main()
