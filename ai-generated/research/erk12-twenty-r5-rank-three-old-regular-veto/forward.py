"""Check the distinct moving F8 true endpoint and cumulative B7 span."""
from pathlib import Path
from os import environ
from hashlib import sha256
from runpy import run_path
R=Path(environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
path=R/'erk12-twenty-f8-dense-five-regular'/'spans.py'
assert sha256(path.read_bytes()).hexdigest()=='f3a3e8f47de6ba12761277f825b7721025752641e6f51e831fc0dcc8b8ce1550'
D=run_path(str(path))
z,o,err=D['zero'],D['one'],D['err']
f=err(((),)*7)
assert len(f)==8 and f[0]==z and not sum(f,z) and f[-1]==o
H,U=D['H'],D['U']
all=[tuple(q)+(z,)*(8-len(q))for q in H+U]+[f]
assert D['rank'](all)==6
print('the literal size-eight bush adds the degree-seven direction; true B7 paid uniformly')
