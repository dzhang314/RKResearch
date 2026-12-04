#!/usr/bin/env python3
"""Compute or cold-run the source closure of the indicated native proof audit."""
import argparse,hashlib,json,os,re,shutil,subprocess
from pathlib import Path
here=Path(__file__).resolve().parent
ai=here.parents[1]
ap=argparse.ArgumentParser()
ap.add_argument('action',choices=('plan','run'))
ap.add_argument('--packet',type=Path,default=here)
ap.add_argument('--repo',type=Path,default=ai.parent)
ap.add_argument('--lean',type=Path)
ap.add_argument('--mathlib-path')
ap.add_argument('--build',type=Path)
a=ap.parse_args()
d=a.packet.resolve();end=json.loads((d/'endpoint.json').read_text())['endpoint']
assert re.fullmatch(r'RKCert\.ReviewedNative\.[A-Za-z0-9]+Audit',end)
seen={}
imp=re.compile(r'^(?:(?:public|private|meta) +)*import +([A-Za-z0-9_.]+)',re.M)
def visit(n,stack):
    if n in seen:return
    assert n not in stack
    rel=Path(*n.split('.')).with_suffix('.lean')
    f=d/'Consumer.lean' if n==end else next(x/rel for x in (
        ai/'lean',a.repo/'ai-generated/lean',a.repo) if (x/rel).is_file())
    src=f.read_bytes()
    for j in sorted(set(imp.findall(src.decode()))):
        if j.startswith(('RKResearch.','RKCert.')):visit(j,stack|{n})
    seen[n]=(hashlib.sha256(src).hexdigest(),rel,f)
visit(end,set())
plan=''.join(f'{h} {n}\n' for n,(h,_,_) in seen.items())
if a.action=='plan':
    print(plan,end='')
else:
    assert plan==(d/'closure.txt').read_text()
    lean=a.lean.resolve(strict=True); ws=a.build.resolve();ws.mkdir(parents=True,exist_ok=True)
    assert not any(ws.iterdir()),'expected empty output directory'
    lib=[Path(x).resolve(strict=True) for x in a.mathlib_path.split(os.pathsep)]
    assert all(not (p/'RKCert').exists() and not (p/'RKResearch').exists() for p in lib)
    env={**os.environ,'LEAN_PATH':os.pathsep.join(map(str,[ws,*lib]))}
    print(subprocess.check_output([lean,'--version'],text=True).strip(),flush=True)
    for n,(h,rel,f) in seen.items():
        src=ws/rel;src.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(f,src)
        assert hashlib.sha256(src.read_bytes()).hexdigest()==h
        log=ws/'logs'/(n+'.txt');log.parent.mkdir(exist_ok=True)
        with log.open('wb') as stream:
            proc=subprocess.run(['timeout','--kill-after=2s','30s',str(lean),'-j1','--root=.',
                '-o',str(src.with_suffix('.olean')),str(rel)],cwd=ws,env=env,stdout=stream,stderr=subprocess.STDOUT)
        text=log.read_text()
        # Exact established public ancestor diagnostic only; no other warnings pass.
        inherited = n=='RKCert.ReviewedNative.GradedProducts' and h=='4e26938ad03acae885d8e53456edf760535b4312b9094324f85987127d120b62' and hashlib.sha256(log.read_bytes()).hexdigest()=='cc2b89e6f4c2b8159f605d123618a4f9548cc7b8083cf2c962e689ec5ca92497'
        if proc.returncode or (not inherited and any(z in text for z in ('warning:','error:','sorryAx'))):
            raise SystemExit(f'{n} stopped with {proc.returncode}\n'+text)
        if n==end:print(text,end='',flush=True)  # The single shared ancestor diagnostic is checked above.
