"""Decision on the actual fixed-fibre lower V and TV pairing rows."""
from pathlib import Path
from hashlib import sha256
from os import environ
import sys
here=Path(__file__).resolve().parent
name="erk12-f12-truthful-contact-low-collapse"
prior=here.parent/name
if not prior.is_dir():prior=Path(environ["RK_RESEARCH_DIR"])/name
m=(prior/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()==(here/"prior.sha256").read_text().strip()
for line in m.decode().splitlines():
    digest,n=line.split()
    assert sha256((prior/n).read_bytes()).hexdigest()==digest
sys.path.insert(0,str(prior))
from ingress import construct,rnk
T=construct()[-1]
assert rnk(T[:4])==4 and rnk(T)==4
print("actual four lower V and TV rows have rank 4 in the original cubic real field")
print("the additional genuine high row has rank 4 jointly; no nonzero cubic V at this old fibre")
