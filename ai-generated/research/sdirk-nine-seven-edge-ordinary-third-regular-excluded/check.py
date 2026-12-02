"""Verify canonical predecessor pins and read the actual indexed K[w] polynomials from the archive."""
from ast import literal_eval
from hashlib import sha256
from pathlib import Path
import json, lzma, re, sys

HERE = Path(__file__).resolve().parent
ROOT = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else HERE.parent
PREFIX = 'sdirk-nine-seven-edge-third-'
PINS = [
    ('regular-one-parameter','f0439578491a0305ec2fca8247b97d55154803e2678edc501b04580c2989c810'),
    ('regular-fourth-pencil','4509b1b835f28fa9a0164735df8bf090048de691f12e3769bce03a00e00af6d8'),
    ('regular-fifth-transpose','5df66dcc6b8b342920756267d15b91f87d1339cc1f46b68f9c77f5ce50697395'),
    ('fifth-required-pole','242b990c72942f2a7a7a7466208ed1d5efd72d48b68bb2664eca852ed630d57a'),
    ('fifth-projective-pivots-excluded','db31fafe323098700324492ec750a1774f75707bc041552ba762d630379de89d'),
    ('fifth-nonfinite-directions-excluded','dda8e5cc5e6d8c2dc611bd75502d48092dc9fb860f874c0b7897be02a817f898'),
    ('fifth-duplicate-sections-excluded','c78e2b81f39032dc35717fc446fb4684cee1609ebc9d1dd65c12ae13ed598e68'),
]
def digest(path):
    return sha256(path.read_bytes()).hexdigest()
dirs=[]
for suffix, expected in PINS:
    parent=ROOT/(PREFIX+suffix); manifest=parent/'SHA256SUMS'
    assert digest(manifest)==expected,(suffix,'manifest')
    for line in manifest.read_text().splitlines():
        hexd,sub=line.split('  ',1); assert digest(parent/sub)==hexd,(suffix,sub)
    for line in (parent/'SOURCE-SHA256SUMS').read_text().splitlines():
        hexd,sub=line.split('  ',1); assert digest(parent/sub)==hexd,(suffix,sub)
    dirs.append(parent)
print('seven canonical predecessor manifests, generated evidence and full source entries checked')
d=json.loads(lzma.decompress((dirs[2]/'coefficients.json.xz').read_bytes()))
atom=[d['polys'][i] for i in d['matrix']['poles']]
groups=((10,13,9),(7,8),(6,3,5,4))
degrees=lambda i:len(atom[i][1])-1
closed=sum((list(g) for g in groups),[])
assert len(closed)==len(set(closed))==9
actual=[(i,degrees(i)) for i in closed]
assert [y for _,y in actual]==[1,4,12,3,13,7,8,17,17]
texts=[(D/'full-exact.txt').read_text() for D in dirs]
ds=literal_eval(re.search(r'^retained factor degrees (\[.*\])$',texts[2],re.M)[1])
assert sorted(y for _,y in actual)==ds and sum(ds)==82
assert set((int(i),int(e))for i,e in re.findall(r'input factor (\d+) degree (\d+)',texts[4]))==set(actual[:3])
assert set(map(int,re.findall(r'original degree (\d+) factor divides complete Norm',texts[5])))==set(ds for _,ds in actual[3:5])
assert set((int(i),int(e))for i,e in re.findall(r'original complete duplicate section (\d+) degree (\d+)',texts[6]))==set(actual[5:])
print('original archive factor indices and degrees:',actual)
print('three exceptional families partition nine retained factors of total degree 82')
