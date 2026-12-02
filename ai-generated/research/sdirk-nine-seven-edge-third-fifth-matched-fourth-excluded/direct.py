"""Rebuild the literal ten rows at the two possible incoming fourth orders, preserving the designated clock in each."""
from pathlib import Path
import importlib.util,json
from hashlib import sha256
from flint import nmod_poly as P,fmpz_mod_poly_ctx as PC,fq_default_ctx as FC
p=Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-third-fifth-matched-earlier-excluded/direct.py';sp=importlib.util.spec_from_file_location('physical_ten_row_prefix',p);l=importlib.util.module_from_spec(sp);sp.loader.exec_module(l)
def run():
 d=json.loads(Path(__file__).resolve().with_name('square.json').read_text())
 for ps,ds in sorted(d.items(),key=lambda x:int(x[0])):
  p=int(ps);q=ds['q'];sha=sha256()
  for t in ds['parts']:
   f=P(t['f'],p);K=FC(modulus=PC(p)(t['f']),fq_type='FQ_NMOD');r=K(list(map(int,P([0,1],p)%f)));s,z=K(t['s']),K(t['z']);m=l.L.Model(K,p,q);unit=K(t['unit']);assert unit!=0
   for a,b,ind in ((r,s,5),(s,r,6)):
    tr=l.true_heads(m,z,a,b,ind);G=[];D=[]
    for n in (1,2,3):
     g,R=tr(K(n));G.append(g);D.append(l.L.det([R[i]for i in t['ix']]+[R[-1]]))
    assert D[0]+D[2]==2*D[1]and G[0]+G[2]==2*G[1]and D[1]*G[0]-D[0]*G[1]==unit
   sha.update(str(t['unit']).encode());print('physical equal-site fourth and fifth are two actual rows',p,f.degree(),'both fourth orders, full two-slope veto')
  print('complete second literal degree 120',p,sha.hexdigest())
if __name__=='__main__':run()
