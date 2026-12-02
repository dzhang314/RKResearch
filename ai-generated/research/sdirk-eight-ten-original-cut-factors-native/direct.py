"""Independent source check: literal tree factorials, parsed source arrays and complete interpolation."""
import argparse, ast, hashlib, importlib.util, json, re
from functools import lru_cache
from itertools import combinations
from math import prod
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument('--repo', type=Path, default=Path(__file__).resolve().parents[3])
args = parser.parse_args()
ai = Path(__file__).resolve().parents[2]
src = ai / 'lean/RKCert/ReviewedNative'
old = args.repo / 'ai-generated/research/sdirk-eight-ten-stage-depth-seven-finite-real-diagonals'
literal = old / 'direct.py'
spec = importlib.util.spec_from_file_location('rk8_literal_factorial', literal)
m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
read = lambda p: p.read_text()
data = read(src/'SDIRK8CutTensorData.lean')
targets = read(src/'SDIRK8CutTargetFactors.lean')
archive = json.loads(read(old/'candidates.json'))
words = {n:ast.literal_eval(a) for n,a in re.findall(r'^def (u[0-9]+) : ZP := (\[[^\n]*\])$',data,re.M)}
sheets = {k:re.findall(r'u[0-9]+',w) for k,w in re.findall(r'^def s(\d{4}) : Sheet ZP := (.*)$',data,re.M)}
factors = {k:{s:int(n) for s,n in re.findall(r'\((\w+),(\d+)\)',w)}
    for k,w in re.findall(r'^def f(\d{4}) : List \(ZP×ℕ\) := (.*)$',targets,re.M)}
units = {k:int(z) for k,z,key in re.findall(r'^def e(\d{4}) := gate (-?\d+) f(\d{4})$',targets,re.M) if k==key}
true = archive['factors']; arr = lambda s:ast.literal_eval(re.search(r'^def '+s+r' : [^\n]* := (\[[^\n]*\])$',targets,re.M)[1])
assert arr('fg')==true['g'] and arr('fL')==true['L']
base = int(re.search(r'^def radix : ℕ := (\d+)$',targets,re.M)[1])
assert base == 2**704
portable = 'ai-generated/lean/RKCert/ReviewedNative/SDIRK8DepthSevenRealDiagonals.lean'
dfile = read((args.repo / portable) if (args.repo / portable).exists() else src/'SDIRK8DepthSevenRealDiagonals.lean')
named = {k:ast.literal_eval(v) for k,v in re.findall(r'^def (d\d+) : List Int := (\[[^\n]*\])$',dfile,re.M)}
assert named=={k:v for k,v in true.items() if k.startswith('d')}
assert len(words)==76 and len(sheets)==15 and all(len(w)==28 for w in sheets.values())
def canon(v):
    w=list(v)
    while w and w[-1]==0:w.pop()
    return w
def times(v,w):return [sum(v[i]*w[k-i] for i in range(max(0,k-len(w)+1),min(k+1,len(v)))) for k in range(len(v)+len(w)-1)]
@lru_cache(None)
def marked(pairs):
    seq=['A']*7;sgn=1
    for pos,bit in pairs:
        seq[pos]='I' if bit else 'C'
        if bit:sgn=-sgn
    return [sgn*a for a in m.raw(''.join(seq))]
grid=range(-147,148); values={name:[m.hor(p,x) for x in grid] for name,p in true.items()}
for a,k,l,d in combinations(range(1,7),4):
    key=f'{a}{k}{l}{d}';s=(a,k,l,d);new=[]
    for ls,rs in [((a,),(l-1,)),((a,),(d-1,)),((k,),(d-1,)),((a,),(l-1,d-1)),((a,k),(d-1,))]:
        for mask in range(1<<(len(ls)+len(rs))):
            z=tuple((q,(mask>>i)&1) for i,q in enumerate(ls+rs))
            t=times(marked(()),marked(z));u=times(marked(z[:len(ls)]),marked(z[len(ls):]))
            new.append(canon([x-y for x,y in zip(t,u,strict=True)]))
    assert [canon(words[n]) for n in sheets[key]]==new
    names={({'fL':'L','fg':'g'}.get(n,n)):v for n,v in factors[key].items()}; unit=units[key]
    assert names==archive['rawResultantFactorization'][key] and unit==archive['rawResultantIntegerUnit'][key] and unit
    deg=sum((len(true[n])-1)*e for n,e in names.items()); assert deg==204
    for j,x in enumerate(grid):
        expected=unit*prod(values[n][j]**e for n,e in names.items())
        assert m.determinant(s,x)==expected,(key,x)
    print(key,'28 original marked slots; 295 raw determinant values; factored degree',deg,flush=True)
assert sum(len(p)-1 for p in named.values())==285 and len(named)==10
print('76 shared original polynomial arrays, 420 occurrences, all 4425 determinant values checked')
print('nonzero factors: ten positive-degree integer polynomials with total degree 285; no claim of a tableau at a root')
