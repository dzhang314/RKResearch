#!/usr/bin/env python3
"""Rebuild the sparse exact-ring proof in a temporary serial Lean overlay."""
from pathlib import Path
import os,sys,time,signal,subprocess,tempfile,json,shutil
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
LEAN=os.environ.get('LEAN') or shutil.which('lean')
if not LEAN:raise SystemExit('Set LEAN to the pinned Lean executable.')
LEAN=str(Path(LEAN).resolve())
AI=ROOT/'ai-generated'/'lean'
mods=['RKCert.Tree','RKCert.Field','RKCert.RootCuts','RKCert.ScaledRootCuts',
      'RKCert.TreeMoments','RKResearch.FiniteRootedTree','RKResearch.OrderConditions',
      'RKResearch.ERK','RKCert.ReviewedOrderBridge',
      'RKCert.NearOrder.ExactSpineScalar','RKCert.NearOrder.ExactSpineTree',
      'RKCert.NearOrder.Support','RKCert.NearOrder.ExactSpineWindow',
      'RKCert.NearOrder.ExactSpineObstruction','RKCert.NearOrder.ExactSpineReviewed',
      'RKCert.NearOrder.ExactSpineAxiomCheck']
print(subprocess.check_output([LEAN,'--version'],text=True).strip(),flush=True)
with tempfile.TemporaryDirectory(prefix='top-spine-lean-') as td:
    build=Path(td);paths=[build]+sorted((ROOT/'.lake'/'packages').glob('*/.lake/build/lib/lean'))
    env=os.environ.copy();env['LEAN_PATH']=':'.join(map(str,paths))
    for mod in mods:
        rel=Path(*mod.split('.')).with_suffix('.lean')
        srcroot=AI if (AI/rel).exists() else ROOT
        out=(build/rel).with_suffix('.olean');out.parent.mkdir(parents=True,exist_ok=True)
        cmd=[LEAN,'-j','1','-M','2800','-R',str(srcroot),'-o',str(out),str(srcroot/rel)]
        log=build/(mod+'.log');start=time.monotonic();peak=0;why='exit'
        with log.open('w') as f:
            p=subprocess.Popen(cmd,stdout=f,stderr=subprocess.STDOUT,env=env,cwd=ROOT,start_new_session=True)
            while p.poll() is None:
                try:
                    status=Path(f'/proc/{p.pid}/status').read_text().splitlines()
                    rss=next(int(x.split()[1])for x in status if x.startswith('VmRSS:'))
                    peak=max(peak,rss)
                except (FileNotFoundError,StopIteration):pass
                if peak>3*1024*1024:
                    why='RSS_LIMIT';os.killpg(p.pid,signal.SIGKILL);break
                if time.monotonic()-start>30:
                    why='TIME_LIMIT';os.killpg(p.pid,signal.SIGKILL);break
                time.sleep(.05)
            rc=p.wait()
        print(json.dumps(dict(module=mod,exit=rc,reason=why,seconds=round(time.monotonic()-start,3),peak_RSS_KiB=peak)),flush=True)
        if rc or mod.endswith('AxiomCheck'):print(log.read_text(),end='',flush=True)
        if rc:raise SystemExit(1)
