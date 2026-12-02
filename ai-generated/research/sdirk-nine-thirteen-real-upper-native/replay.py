#!/usr/bin/env python3
"""List the exact transitive sources or replay one real theorem, without Lake.
The separately checked ancestor identified by the packet is reused by its
exact module closure only. All additional physical, real and order modules
are compiled here, even if another checkout or earlier replay has copies.
"""
from __future__ import annotations
import argparse
from hashlib import sha256
import os
import re
import shutil
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
AI = HERE.parents[1]
AUDITS = {}
IMP = re.compile(r'^(?:(?:public|private|meta) +)*import +([A-Za-z0-9_.]+)', re.M)
SUFFIXES = ['.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig']

def locate(name: str, repo: Path) -> Path:
    if name in AUDITS:
        return AUDITS[name]
    rel = Path(*name.split('.')).with_suffix('.lean')
    for root in (AI/'lean', repo/'ai-generated/lean', repo):
        f = root/rel
        if f.is_file():
            return f
    raise FileNotFoundError(name)

def graph(name: str, repo: Path):
    completed = {}
    def visit(n, stack):
        if n in completed:
            return
        assert n not in stack, n
        f = locate(n, repo)
        data = f.read_bytes()
        for c in sorted(set(IMP.findall(data.decode()))):
            if c.startswith(('RKResearch.','RKCert.')):
                visit(c,stack | {n})
        completed[n] = (sha256(data).hexdigest(),f)
    visit(name,set())
    return completed

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('mode',choices=('plan','run'))
    ap.add_argument('--packet',type=Path,default=HERE)
    ap.add_argument('--repo',type=Path,default=AI.parent)
    ap.add_argument('--lean',type=Path)
    ap.add_argument('--mathlib-path')
    ap.add_argument('--role-build','--ancestor-build',dest='role_build',type=Path)
    ap.add_argument('--build',type=Path)
    args=ap.parse_args()
    import json
    pack=args.packet.resolve()
    spec=json.loads((pack/'endpoint.json').read_text())
    end=spec['endpoint']; prior_name=spec['prior']
    assert all(re.fullmatch(r'RKCert\.ReviewedNative\.[A-Za-z][A-Za-z0-9]*',x) for x in (end,prior_name))
    AUDITS[end]=pack/'Consumer.lean'
    allsrc=graph(end,args.repo)
    roles=graph(prior_name,args.repo)
    assert roles.keys()<=allsrc.keys()
    plan=''.join(f'{h} {n} {"ancestor" if n in roles else "compile"}\n' for n,(h,f) in allsrc.items())
    if args.mode=='plan':
        print(plan,end='')
        return
    if not all((args.lean,args.mathlib_path,args.role_build,args.build)):
        ap.error('run requires --lean --mathlib-path --ancestor-build --build')
    assert plan==(pack/'closure.txt').read_text()
    lean=args.lean.resolve(strict=True); prior=args.role_build.resolve(strict=True)
    ws=args.build.resolve();ws.mkdir(parents=True,exist_ok=True)
    assert not any(ws.iterdir()), 'work directory must be empty'
    library=[]
    for entry in args.mathlib_path.split(os.pathsep):
        p=Path(entry).resolve(strict=True)
        assert not (p/'RKCert').exists() and not (p/'RKResearch').exists()
        library.append(str(p))
    env={**os.environ,'LEAN_PATH':os.pathsep.join([str(ws),*library])}
    print(subprocess.check_output([lean,'--version'],text=True).strip(),flush=True)
    for n,(h,f) in allsrc.items():
        rel=Path(*n.split('.'))
        target=ws/rel
        target.parent.mkdir(parents=True,exist_ok=True)
        if n in roles:
            for suff in SUFFIXES:
                q=(prior/rel).with_suffix(suff)
                assert q.is_file() and q.stat().st_size>0, q
                target.with_suffix(suff).symlink_to(q)
            continue
        ff=target.with_suffix('.lean')
        shutil.copyfile(f,ff)
        assert sha256(ff.read_bytes()).hexdigest()==h
        log=ws/'logs'/(n+'.txt');log.parent.mkdir(exist_ok=True)
        with log.open('wb') as out:
            p=subprocess.run(['timeout','--kill-after=2s','30s',str(lean),'-j1','--root=.',
                '-o',str(target.with_suffix('.olean')),str(rel.with_suffix('.lean'))],
                cwd=ws,env=env,stdout=out,stderr=subprocess.STDOUT)
        body=log.read_text()
        if p.returncode or any(s in body for s in ('warning:','error:','sorryAx')):
            raise SystemExit(f'{n} failed/timed out or reported a warning: {p.returncode}\n'+body)
        print(body,end='',flush=True)

if __name__=='__main__':
    main()
