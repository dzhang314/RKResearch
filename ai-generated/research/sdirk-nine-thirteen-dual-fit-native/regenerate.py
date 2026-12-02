"""Extend the frozen hardest-axis calculation to the entire same grade-five transpose."""
from pathlib import Path
import sys,runpy
from hashlib import sha256
d=Path(__file__).resolve().parent;prior=d.parent/'sdirk-nine-thirteen-dual-axis-native'
sys.path.insert(0,str(prior))
# Check the prior concrete public sources; emit only new files from this extension.
sv='--emit' in sys.argv;args=sys.argv[:];sys.argv=[str(prior/'regenerate.py')]
try:scope=runpy.run_path(str(prior/'regenerate.py'))
finally:sys.argv=args
for key in ['root','P','ns','g','g0','refs','mapping','heads','end','out','mk']:globals()[key]=scope[key]
old=set(out);pages=[['g_m01_1','g_m11_1','g_m01_3','g_m11_3','g_m01_6','g_m11_6','g_m01_8','g_m11_8','g_m01_10','g_m11_10'],[k for k in g if k.startswith('g_adjoint')],['g_actual_'+str(i)for i in [1,2,4]],['g_actual_'+str(i)for i in [5,6,7]],['g_actual_'+str(i)for i in [8,9,10]],['g_actual_'+str(i)for i in [11,12,13]]]
assert {i for chunk in pages for i in chunk}|{g0}==set(g) and sum(map(len,pages))+1==len(g)
pn=[]
for i,keys in enumerate(pages):
 name=P+'FitPage'+str(i);pn.append(name);mk(keys,name)
nm=P+'FitComplete';a=heads([P+'HardAxis']+pn)
a+='def windows : List Window := ['+','.join(g)+']\n'
a+='theorem allChecked : windows.all Window.ok=true := by\n  simp only [windows,List.all_cons,List.all_nil,Bool.true_and,'+','.join('check_'+k for k in g)+']\n\n'
a+='theorem allVanish {K : Type*} [Field K] [CharZero K] (x z : K)\n    (hx : IntegerPolyRootReplay.eval modulus x=0) (hz : z^3-6*z^2+3*z+4=0)\n    (g : Window) (hg : g∈windows) : listValue g.terms x z=0 :=\n  g.vanishes x z hx hz (List.all_eq_true.mp allChecked g hg)\n\n';out[nm]=a+end
files=[P+'Atoms'+str(i).zfill(2)for i in range(2,8)]+pn+[nm]
for name in files:
 s=out[name];f=root/(name+'.lean')
 if sv:f.write_text(s)
 else:assert f.read_text()==s
 print(name,len(s.encode()),sha256(s.encode()).hexdigest())
