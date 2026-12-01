"""Independent original-field interpolation from literal tree words, not the model tensors."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from math import factorial
from functools import lru_cache
from flint import fmpz_poly as Z,fmpq_poly as Q
import json,hashlib
R=Path(__file__).resolve().parent.parent;V=SourceFileLoader('rawHeads',str(R/'sdirk-eight-depth-eight-double-three-five-finite-diagonals/direct.py')).load_module()
B=SourceFileLoader('rawCut',str(R/'sdirk-eight-depth-eight-double-first-nonzero-second/direct.py')).load_module()
X=Z([0,1]);one=Z(1);zero=Z(0)
def prim(f):return f//f.content()
def sha(f):return hashlib.sha256((';'.join(map(str,prim(f)))+';').encode()).hexdigest()
def at(g,side,z):
 u,v=(z,X) if side=='short' else (X,z)
 W=lambda w:V.B.hist(g,u,v,w);main=W('NNN')
 cut=lambda ratio:B.cut(g,B.tail(g,ratio,False),5)
 if side=='short':
  F=cut(v);c=(2,1-g*(1+2*u),1);d=(3,1-g*(1+u),1)
  # At the long end mark a at its true label 3. Keep the raw zero homogeneous pair.
  cv=F(((0,0,1),),(c,));sl=F(((0,1,0),),(c,));qr=F(((0,-cv,sl),),(c,d))
  assert (main.degree(),qr.degree())==(3,12);return [main.resultant(qr)]
 F=cut(u);c=(2,1-g*(1+2*v),1);d=(3,1-g*(1+v),1);DD=W('NIN');xa=W('NCN');yb=W('NNC')
 qr=F(((1,xa,DD),),(c,d));P=[one]
 for a,b in [(g,1),(g*(1+v),1),(g*(1+2*v),1),(DD-xa,DD)]:P=[(b*P[j-1] if j else 0)-(a*P[j] if j<len(P) else 0) for j in range(len(P)+1)]
 H=sum(t*a*B.rawread(g,'C'*j+'N'+s) for j,t in enumerate(P) for s,a in B.tail(g,u,True))
 assert (main.degree(),qr.degree(),H.degree())==(3,9,6)
 return [main.resultant(qr),main.resultant(H)]
def run(z):
 side=z['side'];v=z['ratio'];pw=z['power'];caps={'short':{1:135,2:147},'long':{1:105,2:117}}[side][v]
 rows=[at(g,side,v) for g in range(2,caps+3)];fs=[B.interpolate(col) for col in zip(*rows)]
 if side=='short':full=[V.exact(3,X,v),fs[0]];assert prim(full[0].gcd(full[1]))==X**pw
 else:
  dh=prim(fs[0]//(X**pw));full=[fs[0],dh,fs[1]];assert len(dh.factor()[1])==1 and dh.gcd(fs[1]).degree()==0
 assert [q.degree() for q in full]==z['readDegrees'] and [sha(q) for q in full]==z['original']
 print('literal',side,v,'all',caps+1,'full-degree original integer diagonal interpolation sites; raw clock-cut, no-mark and required full resultant coefficients matched')
for z in json.loads((Path(__file__).resolve().parent/'controls.json').read_text()):run(z)
