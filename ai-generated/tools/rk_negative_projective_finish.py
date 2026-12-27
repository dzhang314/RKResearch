"""Repartition the final nonempty exact-cover checkpoint for parallel replay."""
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from pathlib import Path
import json,sys
import rk_negative_projective_parallel as runner

def atomic(p,obj):
    t=p.with_suffix('.tmp')
    t.write_text(json.dumps(obj,separators=(',',':')))
    t.replace(p)

def main():
    root=Path(sys.argv[1]);index=int(sys.argv[2])
    depth=int(sys.argv[3]);workers=int(sys.argv[4])
    parent=root/f'part-{index:03d}.json'
    base=json.loads(parent.read_text())
    assert base['fingerprint']==runner.fingerprint
    sub=root/f'shards-{index:03d}'
    sub.mkdir(exist_ok=True)
    manifest=sub/'manifest.json'
    # The original checkpoint stays frozen until every shard finishes.
    if manifest.exists():
        meta=json.loads(manifest.read_text())
        if base==meta.get('merged'):
            print('already merged',base['counts']);return
        assert meta['base']==base and meta['depth']==depth
    else:
        seeds=[]
        def partition(box,ids,d):
            if d>=depth:
                seeds.append([list(map(str,box)),ids,d])
            else:
                for b in runner.split(box,d):partition(b,ids,d+1)
        for box,ids,d in base['stack']:partition(tuple(map(F,box)),ids,d)
        assert seeds
        meta=dict(base=base,depth=depth,seeds=seeds)
        # Write all initial shard states before publishing the manifest.
        for i,seed in enumerate(seeds):
            atomic(sub/f'part-{i:03d}.json',dict(fingerprint=runner.fingerprint,
                counts=[0,0,0],stack=[seed]))
        atomic(manifest,meta)
    seeds=meta['seeds']
    print('shards',len(seeds),'base counts',base['counts'],flush=True)
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for r in pool.map(runner.work,[(i,tuple(map(F,s[0])),str(sub)) for i,s in enumerate(seeds)]):
            print(r,flush=True)
    states=[json.loads((sub/f'part-{i:03d}.json').read_text()) for i in range(len(seeds))]
    assert all(s['fingerprint']==runner.fingerprint and not s['stack'] for s in states)
    counts=[base['counts'][j]+sum(s['counts'][j] for s in states) for j in range(3)]
    merged=dict(fingerprint=runner.fingerprint,counts=counts,stack=[])
    # Preserve every unresolved leaf, should any occur. The per-shard
    # files and manifest are the durable merge audit.
    if counts[1]>base['counts'][1]:
        with (root/f'part-{index:03d}.left').open('a') as f:
            for p in sorted(sub.glob('*.left')):f.write(p.read_text())
    meta['merged']=merged
    atomic(manifest,meta)
    atomic(parent,merged)
    print('merged',index,counts,flush=True)
if __name__=='__main__':main()
