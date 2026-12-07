#!/usr/bin/env python3
"""Verify compressed streamed receipts against sealed exact hashes."""
from pathlib import Path
import sys,json,hashlib,zlib,base64
B=Path(__file__).resolve().parent
def main():
    mode=sys.argv[1]if len(sys.argv)>1 else'full'
    d=json.loads((B/'block-digests.json').read_text())
    target=sys.argv[2]if mode=='block'and len(sys.argv)>2 else None
    assert mode in ('full','tiny','block')and(mode!='block'or target in d['full'])
    expected=d['tiny']if mode=='tiny'else d['full']
    if target is not None:expected={target:expected[target]}
    seen=set()
    for line in sys.stdin:
        if not line.startswith('{'):continue
        z=json.loads(line);raw=zlib.decompress(base64.b64decode(z['receipt'],validate=True))
        assert z['encoding']=='zlib+base64+UTF8'
        assert hashlib.sha256(raw).hexdigest()==z['summary_sha256']
        v=json.loads(raw)
        assert v['model']==z['model'] and v['summary']['raw_sha256']==z['raw_sha256']
        assert v['summary']['paths']==z['paths'] and v['summary']['steps']==z['steps']
        assert len(v['summary']['failures'])==z['failures']
        k=z['model']
        if k not in expected:
            assert mode=='block'and k=='all'
            continue
        assert k not in seen
        for label in ('summary_sha256','raw_sha256','paths','steps','failures'):
            assert z[label]==expected[k][label],(k,label,z[label],expected[k][label])
        seen.add(k)
        if k=='all'and mode=='full':assert raw==(B/'summary.json').read_bytes()
    assert seen==set(expected),(seen,set(expected))
    print('PASS',mode,len(seen),'exact receipt digests')
if __name__=='__main__':main()
