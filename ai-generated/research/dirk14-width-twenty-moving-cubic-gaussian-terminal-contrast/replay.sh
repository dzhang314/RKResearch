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
from subprocess import check_output
import sys

here, mode = Path(sys.argv[1]).resolve(), sys.argv[2]
roots = tuple(Path(p).resolve() for p in environ.get('RK_M5_INPUT_ROOTS', str(here.parent)).split(pathsep))
environ['RK_M5_INPUT_ROOTS'] = pathsep.join(str(r) for r in roots)
verifier = 'dirk14-width-twenty-unmarked-zero-moving-rank-three-exclusion/verify_inputs.py'
digest = '86baf31d9e0fc4d0de3df9b11aea93ab06f12868aab7543cbf2694c4f062b38e'
shared = next(r / verifier for r in roots if (r / verifier).is_file() and sha256((r / verifier).read_bytes()).hexdigest() == digest)
exec(compile(shared.read_bytes(), str(shared), 'exec'), {'__file__': str(here / shared.name)})
from itertools import permutations
pins=dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
n='dirk14-width-twenty-single-value-moving-cubic-square-signature'
folder=next(r/n for r in roots if (r/n/'SHA256SUMS').is_file()
            and sha256((r/n/'SHA256SUMS').read_bytes()).hexdigest()==pins[n])
assert check_output(['bash',str(folder/'replay.sh'),mode],env=environ).endswith(
    b'Both forward moving cubic-square signatures, localized pole budgets, and surviving terminal rank scopes checked.\n')
p=643 if mode=='fast' else 673
L=[1,-56,756,-4200,11550,-16632,12012,-3432]
assert L[-1]%p and all(p%k for k in range(2,int(p**0.5)+1)) and all(j%p for j in range(1,8))
def ev(f,x):
    s=0
    for a in reversed(f): s=(s*x+a)%p
    return s
def pmul(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        for j,d in enumerate(b):out[i+j]=(out[i+j]+c*d)%p
    return out
roots_gauss=tuple(j for j in range(p) if ev(L,j)==0)
assert len(roots_gauss)==7 and 0 not in roots_gauss and 1 not in roots_gauss
P=[1]
for j in roots_gauss:P=pmul(P,[-j,1])
assert P==[a*pow(L[-1],-1,p)%p for a in L]
assert all(ev([i*L[i] for i in range(1,len(L))],x) for x in roots_gauss)
def J(f,x,k=0):
    return sum(a*pow(x,i+k+1,p)*pow(i+k+1,-1,p) for i,a in enumerate(f))%p
def det(A):
    v=0
    for js in permutations(range(3)):
        m=(-1)**sum(js[i]>js[j] for i in range(3) for j in range(i+1,3))
        for i,j in enumerate(js):m=m*A[i][j]%p
        v+=m
    return v%p
def solve(A,b):
    if mode=='direct':
        D=det(A);assert D
        return [det([[b[i] if j==k else A[i][j] for j in range(3)] for i in range(3)])*
                pow(D,-1,p)%p for k in range(3)]
    M=[A[i]+[b[i]] for i in range(3)]
    for j in range(3):
        k=next(i for i in range(j,3) if M[i][j])
        M[k],M[j]=M[j],M[k]
        qi=pow(M[j][j],-1,p)
        M[j]=[a*qi%p for a in M[j]]
        for i in range(3):
            if i!=j:
                t=M[i][j]
                M[i]=[(a-t*b)%p for a,b in zip(M[i],M[j])]
    return [row[3] for row in M]
npairs=0
for x in roots_gauss:
    G=[[J([-1,1],x,i+j) for j in range(3)] for i in range(3)]
    b=[-J([-1,1],x,i+3)%p for i in range(3)]
    coeffs=[*solve(G,b),1]
    Q=pmul([-1,1],coeffs)
    assert all(J(Q,x,i)==0 for i in range(3))
    for y in roots_gauss:
        if y==x:continue
        P=pmul([-x,1],Q)
        assert all(J(P,y,k) for k in (0,1))
        npairs+=1
assert npairs==42
print('Seven unit Gram systems and both terminal-contrast primitives at all 42 ordered Gaussian pairs checked.')
PY
