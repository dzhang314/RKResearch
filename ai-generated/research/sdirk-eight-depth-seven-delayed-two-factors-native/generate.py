"""Regenerate exact integer clock-pair moments and the Segre factorization."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpz_poly as Z
from itertools import permutations
import argparse,json
ap=argparse.ArgumentParser()
ap.add_argument('--repo',type=Path,required=True);ap.add_argument('--emit',type=Path)
args=ap.parse_args();R=args.repo.resolve()/'ai-generated/research'
bil=SourceFileLoader('literal_bilateral',str(R/'sdirk-eight-depth-seven-bilateral-thirteen-diagonals/direct.py')).load_module()
g=Z([0,1]); coeff=bil.lit.coeff
def mon(w):return Z(bil.lit.raw(w))
def J(x,y,m):
    p=mon('AAAAAAA');a=mon('AACAAAA')-x*mon('AAAAAA');b=mon('AAAACAA')-y*mon('AAAAAA')
    front=[('AAC',p),('AA',-x*p),('AAA',-a)]
    back=[('CAA',p),('AA',-y*p),('AAA',-b)]
    return sum(t*u*mon(v+m+w) for v,t in front for w,u in back)
def grid(obs):
    a,b,c,d=map(lambda t:obs(*t),[(0,0),(1,0),(0,1),(1,1)])
    return [d-b-c+a,b-a,c-a,a]
M=[grid(lambda x,y:bil.cov(g,x,y,*bil.roles[0]))]+[grid(lambda x,y:J(x,y,m)) for m in ['','C']]
def det(i):
    p=0
    for a in permutations([k for k in range(4)if k!=i]):
        inv=sum(x>y for j,x in enumerate(a)for y in a[j+1:])
        p+=(-1)**(i+inv)*M[0][a[0]]*M[1][a[1]]*M[2][a[2]]
    return p
ds=[det(i) for i in range(4)];Q=ds[0]*ds[3]-ds[1]*ds[2]
E=Z([-5800621768704])*g**12*Z(coeff['L'])**4*Z(coeff['d7'])**2*Z(coeff['d28'])
assert Q==E and [s.degree()for s in ds]==[43,42,42,41]
print('literal root-factorial corner polynomials 8; bilateral rows diagonal degrees',[[v.degree()for v in row]for row in M])
print('original signed minors: degrees 43 42 42 41; exact degree-82 identity −5800621768704 g^12 L^4 d7^2 d28')
# The finite grid simply stores the eight polynomials. Every value gets its own Lean check.
if args.emit:
    out=args.emit;assert out.is_dir() and not any(out.iterdir())
    for n,m in enumerate(['','C']):
        b='false' if n==0 else 'true'
        txt="""module

public import RKCert.ReviewedNative.GradedDelayedIntegerWords

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.Bank
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

"""
        for x,y in [(0,0),(1,0),(0,1),(1,1)]:
            k=str(n)+str(x)+str(y)
            v=J(x,y,m);l='['+','.join(map(str,v))+']'
            txt+=f"def leaf{k} : ZP:={l}\n\n"
            txt+='set_option maxRecDepth 8192 in\nset_option maxHeartbeats 2000000 in\n'
            txt+=f"theorem chk{k} : equalCheck {2**512} (sample {x} {y} {b}) (.atom leaf{k})=true := by decide\n\n"
            txt+=f"theorem pay{k} "+'{K : Type*} [Field K] (g : K) : '+f"eval leaf{k} g=delayed (scalar g) {x} {y} {b} := by\n"
            txt+=f"  simpa only [Packing.read,Int.cast_zero,Int.cast_one] using ((eq_of_packed g chk{k}).symm.trans (sample_spec g {x} {y} {b}))\n\n"
        (out/f'SDIRK8DelayedCorners{n}.lean').write_text(txt+'end RKResearch.Certified.Graded.IntegralWord.Delayed.Bank\n')
