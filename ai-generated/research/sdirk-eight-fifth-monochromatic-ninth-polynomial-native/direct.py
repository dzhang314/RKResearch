"""Check every original Bezout coefficient and independently enumerate all true-cut choices."""
import argparse,ast,itertools,json,re
from math import prod
from pathlib import Path
here=Path(__file__).resolve().parent
parser=argparse.ArgumentParser();parser.add_argument('--repo',type=Path,default=here.parents[2]);args=parser.parse_args()
S=here.parents[1]/'lean/RKCert/ReviewedNative'
W=args.repo/'ai-generated/research/sdirk-eight-ten-stage-depth-seven-finite-real-diagonals'
A=json.loads((W/'candidates.json').read_text());catalog=A['factors'];classes={}
original={k:frozenset(set(s)-{'g','L','d9'}) for k,s in A['rawResultantFactorization'].items()}
def add(a,b):return [x+y for x,y in itertools.zip_longest(a,b,fillvalue=0)]
def mul(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):v[i+j]+=x*y
    return v
c=(S/'SDIRK8ResidualFactorGroups.lean').read_text()
for n,s in re.findall(r'^def group([A-D]) : Expr := (.*)$',c,re.M):
    names=re.findall(r'\bd\d+\b',s);assert len(set(names))==len(names)
    p=[1]
    for name in names:p=mul(p,catalog[name])
    classes[n]=(frozenset(names),p)
assert {x[0] for x in classes.values()}==set(original.values()) and len(classes)==4
for i,j in itertools.combinations(sorted(classes),2):
    n=i+j;s=(S/('SDIRK8ResidualFactor'+n+'.lean')).read_text()
    pars=[ast.literal_eval(re.search(r'^def gcofactor'+n+t+r' : ZP := (\[.*\])$',s,re.M)[1]) for t in 'LR']
    z=int(re.search(r'\s+(\d+) \(by decide\) (\d+) \(by decide\)$',s,re.M)[1]);assert z>0
    v=add(mul(classes[i][1],pars[0]),mul(classes[j][1],pars[1]))
    assert v[0]==z and not any(v[1:])
    print(n,'complete ordinary Z[X] Bezout identity, multiplier degrees',len(pars[0])-1,len(pars[1])-1,'nonzero constant bits',z.bit_length())
q0=(S/'SDIRK8FiveMarkNinth.lean').read_text()
table=re.findall(r'^  \| (\d),(\d) => \(⟨⟨(\d),(\d),(\d),(\d)⟩,(\d),(\d)⟩,⟨⟨(\d),(\d),(\d),(\d)⟩,(\d),(\d)⟩\)$',q0,re.M)
seen=set();quartets=set()
for row in table:
    m,e,*c=map(int,row);assert (m,e) not in seen and m!=e;seen.add((m,e))
    M=set(range(1,7))-{m};D=M-{e}
    assert len(M)==5 and len(D)==4
    # Rebuild all legal height quartets and independently choose rank cuts from
    # strictly between the specified input/output levels, not from mark counts.
    eligible={t for t in itertools.combinations(sorted(M),4) if any(t[0]<k<t[2] for k in D) and any(t[1]<k<t[3] for k in D)}
    tags=[]
    for a,b,l,d,r,s in [c[:6],c[6:]]:
        u=a,b,l,d;assert u in eligible and r in D and s in D and a<r<l and b<s<d
        k=''.join(map(str,u));tags.append(original[k]);quartets.add(k)
    assert tags[0].isdisjoint(tags[1])
    assert set.intersection(*(set(A['rawResultantFactorization'][''.join(map(str,t))]) for t in eligible))=={'g','L','d9'}
assert seen==set(itertools.permutations(range(1,7),2))
print('30 ordered missing / extra positions, 60 explicit legal quartets, no extra mark used as a rank cut')
print('every eligible-quartet common intersection is exactly {g,L,d9}, and both removed roots have independent physical guards')
