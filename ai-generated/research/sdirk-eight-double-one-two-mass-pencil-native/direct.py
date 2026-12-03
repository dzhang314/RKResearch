"""Independent original five-row reverse-tap calibration, in the old normalized product coordinate."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from ast import literal_eval
from flint import fmpq_poly as Q
import argparse,re
H=Path(__file__).resolve().parent
ap=argparse.ArgumentParser();ap.add_argument('--repo',type=Path,default=H.parents[2]);a=ap.parse_args()
B=a.repo/'ai-generated';O=SourceFileLoader('earlier_quintic',str(B/'research/sdirk-eight-depth-seven-double-one-two-impossible/certify.py')).load_module()
txt=next(p for p in (H.parents[1]/'lean/RKCert/ReviewedNative/SDIRK8SignedFiveMassData.lean',B/'lean/RKCert/ReviewedNative/SDIRK8SignedFiveMassData.lean')if p.is_file()).read_text()
def read(s):return Q(literal_eval(s[0]))/int(s[1])
def atom(n):return read(re.search(r'def '+n+r' : Atom := ⟨(\[[^\n]+?\]),(\d+)⟩',txt).groups())
def group(n,N):
    return [read(q)for q in re.findall(r'  \| [0-3_]=>⟨(\[[^\n]+?\]),(\d+)⟩',txt.split('def '+n+' : Fin '+str(N)+'→Atom\n')[1].split('\n\n')[0])]
F=O.F;g=O.g;S=atom('sumA');assert S==F((2+O.S)*g)
m0=group('biasMass',5);m1=group('slopeMass',5);assert len(m0)==len(m1)==5
for (u,v),b,c in zip(O.m,m0,m1):
    assert F(g**4*u+g**4*(1-S*O.gi)*v)==b and F(g*g*v)==c
p=group('sumPoly',4);q=group('monicPoly',4);r0=atom('rLin0');r1=atom('rLin1');r4=atom('monoScale')
for y,old in zip(O.c,O.d):
    x=1-y;r=2*old;assert F(sum((t*x**j for j,t in enumerate(p)),O.zero)-r*(r0+r1*x))==0
    assert F(x**4+sum((t*x**j for j,t in enumerate(q)),O.zero)-r4*r)==0
print('identical original-field second-clock sum, all five affine biases/slopes after exact free-variable change, both fits at every physical suffix clock')
