"""Reconstruct every projective root direction on the already matched sections, including both true signed projection factors."""
from pathlib import Path
import importlib.util,json,sys
from flint import nmod_poly as P
root=Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-third-free-second-clock-finite'
sys.path.insert(0,str(root))
z=importlib.util.spec_from_file_location('s9fullprojectivesource',root/'certify.py');p0=importlib.util.module_from_spec(z);z.loader.exec_module(p0)
for ps,s in sorted(json.loads((root/'control.json').read_bytes()).items(),key=lambda z:int(z[0])):
 p=int(ps);c=p0.finite(p,s['F'],s['Q']);assert all(v==s[k]for k,v in c.items())
 g=sorted(((len(t['f'])-1,int((P(t['beta'],p)*P(t['unit'],p)).resultant(P(t['f'],p))))for t in c['parts']))
 assert sum(i for i,_ in g)==60 and all(v for _,v in g)
 print('full projective carrier and all reduced product norms',p,s['q'],g)
