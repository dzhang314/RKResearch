"""Reconstruct the whole original head for three trial split reciprocals in every residue field."""
import importlib.util,json
from pathlib import Path
from flint import fmpz_mod_poly_ctx as PC,fq_default_ctx as FC,nmod_poly as P
from hashlib import sha256
pre=Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-third-free-fourth-match-cover'
spec=importlib.util.spec_from_file_location('literal_basis_and_taps',pre/'direct.py');L=importlib.util.module_from_spec(spec);spec.loader.exec_module(L)
def run():
 src=json.loads(Path(__file__).resolve().with_name('square-data.json').read_text());pr=json.loads((pre/'fibre-data.json').read_text())
 for ps,tab in sorted(src.items(),key=lambda v:int(v[0])):
  p=int(ps);q=pr[ps]['q']
  for c,part in enumerate(tab):
   deg=0;dig=sha256()
   for comp in part:
    mm=P(comp['f'],p);F=FC(modulus=PC(p)(comp['f']),fq_type='FQ_NMOD');m=L.Model(F,p,q);z=F(list(map(int,P([0,1],p)%mm)));w=F(comp['tau']);DET=[];Gram=[]
    for x in (1,2,3):
     head=L.prefix(m,z,c,F(x));hs,m3,f3,cols,pro,D,Y=head;rows,matched,sw=L.read(m,head,c,w);S=[w,-Y,D];wt=[v/L.ev(S,h)for v,h in zip(sw,hs)];six=[m.mm[2][i]for i in range(3)]+[m.mu(2,m.L[3]),m.mu(2,[m.zero]+m.L[3]),m.mu(2,L.mul(m.L[3],m.L[3]))];cov=[[m.one]*7,hs,[v*v for v in hs],f3,[v*x for v,x in zip(hs,f3)],[v*v for v in f3]]
     a,b,d,e,g,s=[v-L.dot(wt,co)for v,co in zip(six,cov)];Gram.append(L.det([[a,b,e],[b,d,g],[e,g,s]]));DET.append(L.det([rows[j]for j in comp['ix']]+[matched]))
    assert Gram[0]+Gram[2]==2*Gram[1] and DET[0]+DET[2]==2*DET[1];res=DET[1]*Gram[0]-DET[0]*Gram[1];assert res!=0 and list(map(int,res.polynomial()))==comp['unit'];deg+=mm.degree();dig.update(str(comp['unit']).encode())
   print('literal head taps, separate individual R₂ cardinals and original F₃² in every marked component',p,c,deg,dig.hexdigest())
if __name__=='__main__':run()
