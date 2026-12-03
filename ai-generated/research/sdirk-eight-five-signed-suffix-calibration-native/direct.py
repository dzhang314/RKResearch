"""Independently reconstruct all five literal normalized reverse rows; compare each projected coefficient."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from ast import literal_eval
from flint import fmpq_poly as Q
import argparse,re
H=Path(__file__).resolve().parent
ap=argparse.ArgumentParser();ap.add_argument('--repo',type=Path,default=H.parents[2]);a=ap.parse_args()
B=a.repo/'ai-generated';old=SourceFileLoader('original_reverse_rows',str(B/'research/sdirk-eight-depth-seven-no-singleton-first/certify.py')).load_module()
y,n,p,d,_=old.run();txt=next(f for f in (H.parents[1]/'lean/RKCert/ReviewedNative/SDIRK8SignedFiveCalibrationData.lean',B/'lean/RKCert/ReviewedNative/SDIRK8SignedFiveCalibrationData.lean') if f.is_file()).read_text()
def atoms(name):
    t=txt.split('def '+name+' : Fin 5→Atom\n',1)[1].split('\n\n',1)[0]
    v=[Q(literal_eval(s))/int(den) for s,den in re.findall(r'  \| [0-3_]=>⟨(\[[^\n]+?\]),(\d+)⟩',t)];assert len(v)==5
    return v
nu=atoms('nuAtom');q=atoms('rAtom')
assert nu==p[4] and q==[2*v for v in d] and all(v!=0 for v in nu) and len({str(v) for v in y})==5
assert all(old.F(a*b)==1 for a,b in zip(nu,atoms('invNu')))
for i in range(5):
    for j in range(i+1,5):
        s,den=re.search(r'def diffinv'+str(i)+str(j)+r' : Atom := ⟨(\[[^\n]+?\]),(\d+)⟩',txt).groups()
        assert old.F((y[i]-y[j])*Q(literal_eval(s))/int(den))==1
print('full original-field normalized reverse tap reconstruction agrees individually: five masses, five signed defects, five live-weight guards, ten clock gaps')
