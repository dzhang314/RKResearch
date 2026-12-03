"""Check printed native tables against the integer archive and the original six-root integrals."""
from pathlib import Path
from subprocess import check_output
from ast import literal_eval
import hashlib,json,lzma,re,sys
r=Path(__file__).resolve().parent
src=r.parents[1]/'lean/RKCert/ReviewedNative'
parent=r.parent/'sdirk-eight-nine-chain-lost-six-nodal-rational'
raw=lzma.decompress((parent/'witness.json.xz').read_bytes())
assert hashlib.sha256(raw).hexdigest()=='0967cd4361d4291d278ecd3013651f61d31dc7238195fd7479ddfcc4de8e5765'
def seq(s,k):
    body=re.search(r'^def '+k+r' : Seq\n(.*?)^  \| _=>\[\]',s,re.M|re.S)[1]
    d={int(i):literal_eval(v)for i,v in re.findall(r'^  \| (\d+)=>(\[.*\])$',body,re.M)}
    return [d.get(i,[]) for i in range(1+max(d))]
def Z(s,k):return literal_eval(re.search(r'^def '+k+r' : ZP := (\[.*\])$',s,re.M)[1])
def dic(q):return {(i,j):v for j,row in enumerate(q)for i,v in enumerate(row)if v}
def product(a,b):
    z={}
    for (i,j),c in a.items():
        for (k,l),d in b.items():z[i+k,j+l]=z.get((i+k,j+l),0)+c*d
    return z
def diff(a,b):return {k:a.get(k,0)-b.get(k,0)for k in a.keys()|b.keys()if a.get(k,0)!=b.get(k,0)}
assert check_output([sys.executable,'-B',parent/'direct.py'])==(parent/'direct-exact.txt').read_bytes()
for A in json.loads(raw):
    u=A['u']
    def read(k):return (src/f'SDIRK8Nodal{k}{u}.lean').read_text()
    data=read('Input');Q=[dic(seq(data,f'q{u}_{i}{j}')) for i in range(2)for j in range(3)]
    assert Q==[dic(q)for row in A['q']for q in row]
    a,b,c,s,t,v=Q
    for i,v0 in enumerate([diff(product(a,v),product(c,s)),diff(product(a,t),product(b,s)),diff(product(b,v),product(c,t))]):
        assert dic(seq(data,f'minor{u}_{i}'))==v0
    assert seq(data,f'critical{u}')==A['r']
    co=read('Cofactors');un=read('Univariate')
    assert seq(co,f'shiftU{u}')==A['U'] and seq(co,f'shiftV{u}')==A['V'] and Z(co,f'nodalTarget{u}')==A['target']
    assert [Z(un,f'euclidL{u}'),Z(un,f'euclidR{u}'),int(re.search(r' : ℤ := (\d+)',un)[1])]==A['bezout']
    print('ratio',u,': six literal moment coefficient tables, three undivided minors, R, U, V, T, and the full nonzero integer identity match.')
print('Independent original sparse integration, head/clock signs, padded determinant and characteristic-zero Bezout replay matched byte-for-byte.')
