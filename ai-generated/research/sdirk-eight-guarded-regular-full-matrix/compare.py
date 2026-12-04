"""Compare every entry of the normalized first four rows with the separately derived
physical-matrix model on both complete characteristic-1009 diagonal fibres."""
from pathlib import Path
import importlib.util,sys,os,tempfile
from io import StringIO
from contextlib import redirect_stdout
import late
G=late.G
R=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
p16=R/'sdirk-eight-single-vertical-original-reconstructed-square'/'whole-model.py'
spec=importlib.util.spec_from_file_location('prior',p16);old=importlib.util.module_from_spec(spec);spec.loader.exec_module(old)
def go(u,dst):
 nn=['One','Two'][u-1];m=old.m
 with redirect_stdout(StringIO()):v,a,x,_=m.phase(u,1009,lambda *_:None)
 g=m.Fr([0,1]);t=g*v
 def lm(cs):
  s=m.Fr(0)
  for z in reversed(cs):s=z+v*s
  return s
 def lg(cs):
  s=m.Fr(0)
  for z in reversed(cs):s=z+g*s
  return s
 w,h,k=[lm([lg(c)for c in e])for e in old.hop_cells(u)];M=old.scalar_model(g,t,a,x,-(h+a*k),w,m.solve)
 data0=G.guard/f'SDIRK8Guarded{nn}RegularData.lean';data1=dst/f'SDIRK8Guarded{nn}LateData.lean';regs=[[],['t'],['m20','adj'],['m30','m31','m32'],['m40','m41','m42','m43']]
 for i in range(5):
  for j in range(5):
   res=m.Fr(G.datum(data0 if i<4 else data1,regs[i][j]+'Res')) if j<i else m.Fr(0);rhs=M[i][j] if j<i else m.Fr(0)
   assert res.d.gcd(m.D)==rhs.d.gcd(m.D)==1 and (res.n*rhs.d-rhs.n*res.d)%m.D==0
 print('phase',u,'all 25 strict-matrix coordinates agree on the entire degree',m.D.degree(),'fibre')
if __name__=='__main__':
 for u in (1,2):go(u,Path(sys.argv[1]))
