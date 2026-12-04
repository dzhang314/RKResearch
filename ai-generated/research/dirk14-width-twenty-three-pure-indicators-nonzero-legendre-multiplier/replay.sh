#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
here="$(cd "$(dirname "$0")" && pwd)"
mode=fast
if test "$#" -gt 0; then mode="$1"; fi
test "$#" -le 1 && { test "$mode" = fast || test "$mode" = direct; } || { echo 'usage: bash replay.sh [fast|direct]' >&2; exit 2; }
python3 - "$here" "$mode" <<'PY'
from hashlib import sha256
from os import environ, pathsep
from pathlib import Path
import sys

here, mode = Path(sys.argv[1]).resolve(), sys.argv[2]
roots = tuple(Path(p).resolve() for p in environ.get('RK_M5_INPUT_ROOTS', str(here.parent)).split(pathsep))
environ['RK_M5_INPUT_ROOTS'] = pathsep.join(str(r) for r in roots)
verifier = 'dirk14-width-twenty-unmarked-zero-moving-rank-three-exclusion/verify_inputs.py'
digest = '86baf31d9e0fc4d0de3df9b11aea93ab06f12868aab7543cbf2694c4f062b38e'
shared = next(r / verifier for r in roots if (r / verifier).is_file() and sha256((r / verifier).read_bytes()).hexdigest() == digest)
exec(compile(shared.read_bytes(), str(shared), 'exec'), {'__file__': str(here / shared.name)})
from itertools import combinations, permutations
p=643 if mode=='fast' else 673
poly=[1,-56,756,-4200,11550,-16632,12012,-3432]
assert all(p%d for d in range(2,int(p**0.5)+1)) and poly[-1]%p and all(d%p for d in range(1,8))
def ev(f,z):
    a=0
    for v in reversed(f): a=(a*z+v)%p
    return a
nodes=tuple(i for i in range(p) if ev(poly,i)==0)
assert len(nodes)==7 and 0 not in nodes and 1 not in nodes
assert all(ev([i*poly[i] for i in range(1,len(poly))],z) for z in nodes)
def prod(ns):
    f=[1]
    for z in ns:
        out=[0]*(len(f)+1)
        for i,a in enumerate(f):out[i]=(out[i]-a*z)%p;out[i+1]=(out[i+1]+a)%p
        f=out
    return f
assert prod(nodes)==[v*pow(poly[-1],-1,p)%p for v in poly]
def J(f,z,k=0):
    return sum(a*pow(z,i+k+1,p)*pow(i+k+1,-1,p) for i,a in enumerate(f))%p
def bary(ns,z):
    D=1
    for n in ns:
        if n!=z: D=D*(z-n)%p
    assert D
    return pow(D,-1,p)
def rank_fast(rows):
    A=[r[:] for r in rows]; k=0
    for j in range(4):
        i=next((i for i in range(k,len(A)) if A[i][j]),None)
        if i is None:continue
        A[k],A[i]=A[i],A[k]
        inv=pow(A[k][j],-1,p)
        for i in range(k+1,len(A)):
            t=A[i][j]*inv%p
            A[i]=[(v-t*w)%p for v,w in zip(A[i],A[k])]
        k+=1
    return k
def det_direct(rows):
    D=0
    for js in permutations(range(4)):
        m=(-1)**sum(js[i]>js[j] for i in range(4) for j in range(i+1,4))
        for i,j in enumerate(js):m=m*rows[i][j]%p
        D+=m
    return D%p
n=0
for target in nodes:
    F=prod(x for x in nodes if x!=target)
    assert ev(F,target)
    for earlier in nodes:
        if earlier!=target:
            assert J(F,earlier)
            n+=1
assert n==42
n=0
for three in combinations(nodes,3):
    F=prod(three)
    for fourth in nodes:
        if fourth in three:continue
        four=(*three,fourth); G=prod(four)
        rows=[[J(F,x,k)*bary(three,x)%p for x in three]+[0] for k in (0,1)]
        rows += [[pow(x,k,p)*J(G,x)*bary(four,x)%p for x in four] for k in (0,1)]
        rows += [[J(G,x,1)*bary(four,x)%p for x in four]]
        if mode=='fast':
            assert rank_fast(rows)==4
        else:
            assert any(det_direct(m) for m in combinations(rows,4))
        n+=1
assert n==140
print('42 Gaussian cross primitives and 140 four-column inverse-head systems verified in a complete split reduction.')
PY
