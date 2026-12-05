#!/usr/bin/env python3
"""Resume local replay by auditable complete model chunks; assemble compact summaries."""
from common import *
import gzip,argparse
from replay import process
def read(p):
    with gzip.open(p,'rt')as f:return json.load(f)
def run(fmt):
    lab=f'local{fmt}'
    rr=[];C=[]
    for m in MODELS:
        i=m['index'];chunk=BASE/f'{lab}-chunk{i:02d}.json.gz'
        if not chunk.exists():process(fmt,False,i)
        z=read(chunk);r=z['report'];c=z['cells']
        assert all(x['model']==m['id']for x in c)
        assert r['records']==len(METHODS)*len(m['states'])*4*4 and len(c)==len(METHODS)*4
        rr.append(r);C.extend(c);print(lab,m['id'],len(C),'cells',flush=True)
    report={}
    for k in rr[0]:
        if k.startswith('max'):report[k]=max(r[k]for r in rr)
        elif k in ('format','global','MPFR','gmpy2'):assert len({r[k]for r in rr})==1;report[k]=rr[0][k]
        else:report[k]=sum(r[k]for r in rr)
    assert report['records']==112640
    with gzip.GzipFile(BASE/(lab+'-cells.json.gz'),'wb',mtime=0)as f:f.write(json.dumps({'report':report,'cells':C},separators=(',',':'),sort_keys=True,allow_nan=False).encode())
    dump(BASE/(lab+'-replay.json'),report);print(lab,report,flush=True)
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('format',type=int,choices=[32,64]);q=a.parse_args();run(q.format)
