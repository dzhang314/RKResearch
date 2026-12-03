"""Exact source binding for prior certified physical banks and coefficient data."""
from hashlib import sha256
from pathlib import Path
import contextlib,io,os,runpy,sys
here=Path(__file__).resolve().parent
pref="dirk14-m6-two-two-live-bw-"
key44="twelve-head-formal-pole-shared-four-four-bilateral"
key123="twelve-head-formal-pole-first-three-mark-loci"

def where(st):
    name=pref+st
    T=dict(l.split('\t') for l in (here/'PINNED.tsv').read_text().splitlines()[1:])
    roots=os.environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(os.pathsep)
    return next(Path(r)/name for r in roots if (Path(r)/name/'SHA256SUMS').is_file()
                   and sha256((Path(r)/name/'SHA256SUMS').read_bytes()).hexdigest()==T[name])

def checked(st,mode):
    p=where(st)
    old=sys.argv[:];sys.argv=[str(p/'gate.py'),mode]; sys.path.insert(0,str(p))
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            z=runpy.run_path(str(p/'gate.py'))
    finally:
        sys.argv=old;sys.path.pop(0)
    return z

def tools44():
    p=where(key44);sys.path.insert(0,str(p))
    try:
        import cover,disks
    finally:sys.path.pop(0)
    return cover,disks
