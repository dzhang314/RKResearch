"""Literal comparison with the independently solved, reversed-tap nonlinear controls."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from ast import literal_eval
from flint import fmpq_poly as Q
import argparse,re,sys
sys.set_int_max_str_digits(0)
H=Path(__file__).resolve().parent
ap=argparse.ArgumentParser();ap.add_argument('--repo',type=Path,default=H.parents[2]);arg=ap.parse_args()
pub=arg.repo/'ai-generated';O=SourceFileLoader('independent_shifted_fits',str(pub/'research/sdirk-eight-depth-seven-double-one-two-impossible/certify.py')).load_module()
def read(n):
    rel=Path('lean/RKCert/ReviewedNative')/(n+'.lean')
    return next(f for f in [H.parents[1]/rel,pub/rel] if f.is_file()).read_text()
def atom(txt,n):
    q,d=re.search(r'def '+n+r' : Atom := ⟨(\[[^\n]+?\]),(\d+)⟩',txt).groups();return Q(literal_eval(q))/int(d)
def vec(txt,n,N):
    pt=txt.split('def '+n+' : Fin '+str(N)+'→Atom\n')[1].split('\n\n')[0]
    r=[Q(literal_eval(q))/int(d) for q,d in re.findall(r'  \| [0-5_]=>⟨(\[[^\n]+?\]),(\d+)⟩',pt)]
    assert len(r)==N;return r
d=read('SDIRK8OneTwoQuinticData');M=read('SDIRK8SignedFiveMassData')
A=atom(M,'sumA');F,g=O.F,O.g
shift=[F(1-A*O.gi),F(O.gi**2)]
def subp(P):
    z=[]
    for t in reversed(P):z=O.add(O.mul(z,shift),[t])
    return z
f0,f1=[vec(d,'squareF'+str(j),6) for j in range(2)]
u0,u1=[vec(d,n,5) for n in ['uConst','uSlope']]
Ac=[atom(d,'cSquare'+str(k)) for k in range(2)]
assert F(g*(2+O.S))==A
for i,(l,s) in enumerate(O.U):
    assert u0[i]==F(g**4*(l+s*shift[0])) and u1[i]==F(g**4*s*shift[1])
K0=40320**2*4
assert Ac==[F(K0*g**6*O.ac[0]),F(K0*g**7*(O.ac[0]+O.ac[1]))]
assert f0==O.scale(subp(O.Fs[0]),F(K0*g**26))
assert f1==O.scale(subp(O.add(O.Fs[0],O.Fs[1])),F(K0*g**27))
print('two true squared constants, all ten affine quartic cofactors, and both six-coefficient quintics independently reproduce under the original affine product-coordinate change')
Z=[atom(read('SDIRK8OneTwoBezoutData'+str(j)),'bez'+str(j))for j in range(10)]
assert O.add(O.mul(f0,Z[:5]),O.mul(f1,Z[5:]))==[O.one]
print('all ten normalized quartic Bezout coefficients as published in Lean multiply the independently reconstructed quintics to the original unit; all ten powers checked')
