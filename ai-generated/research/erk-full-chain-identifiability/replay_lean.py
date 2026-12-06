#!/usr/bin/env python3
"""Replay the three new modules against the prebuilt exact-spine dependency tree.
Requires a compatible Lean executable, prebuilt dependency-object directory,
and existing mathlib/package object directories. Writes only a fresh local build.
"""
import argparse,os,subprocess,tempfile
from pathlib import Path
P=argparse.ArgumentParser();P.add_argument('--lean',required=True);P.add_argument('--dep-build',type=Path,required=True);P.add_argument('--packages',type=Path,required=True);P.add_argument('--repository',type=Path);a=P.parse_args()
source=Path(__file__).resolve().parent
if a.repository:subprocess.run(['sha256sum','-c',str(source/'LEAN-INPUTS.sha256')],cwd=a.repository.resolve(),check=True)
with tempfile.TemporaryDirectory(prefix='full-chain-check-') as tmp:
    root=Path(tmp)
    for f in a.dep_build.resolve().rglob('*'):
        if f.is_file():
            d=root/f.relative_to(a.dep_build.resolve());d.parent.mkdir(parents=True,exist_ok=True);d.symlink_to(f)
    env=dict(os.environ,LEAN_PATH=':'.join(map(str,[root,*sorted(a.packages.resolve().glob('*/.lake/build/lib/lean'))])))
    for m in ('FullChainIdentifiability','FullChainReviewed','FullChainAxiomCheck'):
        name=f'RKCert/NearOrder/{m}.lean';obj=(root/name).with_suffix('.olean');obj.parent.mkdir(parents=True,exist_ok=True)
        subprocess.run([a.lean,'-j','1','-M','2800','-R',str(source),'-o',str(obj),str(source/name)],env=env,check=True)
        print(m,'exit 0',flush=True)
