"""Regenerate stock interval proofs for the exact DIRK13 root circuit.

The generic enclosure and kernel page templates are reused from the sibling
ERK11 packets. Module/namespace names and the finite circuit data are new.
"""
from pathlib import Path
import argparse
import sys
import math
import importlib.util
import re
import sympy as sp
from lattice_program import ROOT, ops2, consts, out, arr, it, named

p=argparse.ArgumentParser()
p.add_argument('out',type=Path)
args=p.parse_args()
d=args.out.resolve(); d.mkdir(parents=True,exist_ok=True)
stock=ROOT.parent/'erk11-seventeen-kernel-root-audit'
native=ROOT.parent/'erk11-seventeen-native-real-root'
N=len(ops2); W=24; B=192; RB=90
def rename(t):
    t=t.replace('ERKShort','D13RationalRoot').replace('ERKContraction','D13Contraction')
    t=re.sub(r'^(import |public import )(?=(?:Short\w+|BanachRoot|IntervalSound|JetSound|Evaluation|Precondition|MatrixSound|RealRoot)\b)',r'\1D13',t,flags=re.M)
    return t
def put(t,n): (d/(n+'.lean')).write_text(rename(t))

# Reuse the independently audited outward interval arithmetic and table renderer.
# A temporary import alias targets our literal program rather than the ERK circuit.
import lattice_program
sys.modules['make_program']=lattice_program
spec=importlib.util.spec_from_file_location('trace_numeric',stock/'trace_numeric.py')
trace_numeric=importlib.util.module_from_spec(spec)
spec.loader.exec_module(trace_numeric)
R,cen,pre=trace_numeric.trace(B,RB)
z=trace_numeric.I(0); o=trace_numeric.I(1<<B)
def dot(a,b): return sum((x*y for x,y in zip(a,b)),z)
off=[dot([trace_numeric.I(x) for x in row],[R[j][0] for j in out]).mag() for row in pre]
lip=[sum(((o if i==j else z)+-dot([trace_numeric.I(x) for x in row],
      [R[k][2][j] for k in out])).mag() for j in range(8)) for i,row in enumerate(pre)]
assert all(2**40*a < 2**(B-RB) for a in off),off
assert all(2**20*a < 2**B for a in lip),lip
print('outward integer trace meets original strong margins')

# The published renderer is reused rather than reimplemented: supply our table
# using a linked temp module and rewrite only the output path/width constants.
sys.modules['trace_numeric']=trace_numeric
original=(stock/'short_gen.py').read_text()
def render_put(s,p): put(s,'D13'+Path(p).stem)
# Its output registration is sandboxed to d, and no file from the templates is altered.
original=original.replace("d=ROOT/'short';d.mkdir(exist_ok=True)","d=DEST;d.mkdir(exist_ok=True)")
original=original.replace('def put(s,p):p.write_text(s)','def put(s,p):render_put(s,p)')
original=original.replace("p=ROOT/'Audit.lean'","p=STOCK/'Audit.lean'")
original=original.replace("sum(p.stat().st_size for p in d.glob('ShortData*.lean'))","sum(p.stat().st_size for p in d.glob('D13ShortData*.lean'))")
exec(compile(original,'short_gen.py','exec'),{'DEST':d,'STOCK':stock,'render_put':render_put})

pages=(N+W-1)//W
s=[f'import ShortChecked{j:02}' for j in range(pages)]+[f'import ShortFinal{i}' for i in range(8)]
s+=['namespace ERKShort','set_option maxRecDepth 50000','set_option maxHeartbeats 0','''private theorem of_page {a n i : Nat} (h : pageOK a n=true) (lo : a≤i) (hi : i<a+n) :
    line i = some (logged i) := by
  have hp:=List.all_eq_true.mp h (i-a) (List.mem_range.mpr (by omega))
  change lineOK (a+(i-a))=true at hp
  have hh : a+(i-a)=i := by omega
  rw [hh] at hp
  exact of_decide_eq_true hp
''',f'theorem all_registers (i : Nat) (hi : i<{N}) : line i=some (logged i) := by']
for j in range(pages):
    stop=min((j+1)*W,N)
    if j+1<pages: s += [f'  by_cases h{j} : i<{stop}',f'  · exact of_page page{j:02} (by omega) (by omega)']
    else: s += [f'  exact of_page page{j:02} (by omega) (by omega)']
s += ['theorem every_norm (i : Nat) (hi : i<8) : 2^40*off i<rad.natAbs ∧ 2^20*lip i<U.natAbs := by']
for i in range(7): s += [f'  by_cases h{i} : i={i}',f'  · subst i; exact norm{i}']
s += ['  have h : i=7 := by omega', '  subst i; exact norm7',
      '#print axioms all_registers','#print axioms every_norm','end ERKShort','']
put('\n'.join(s),'D13ShortTheorem')
for i in range(8):
    put(f'''import ShortKernelBase
namespace ERKShort
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem norm{i} : 2^40*off {i}<rad.natAbs ∧ 2^20*lip {i}<U.natAbs := by decide +kernel
end ERKShort
''',f'D13ShortFinal{i}')

mat=sp.Matrix(pre)
mi=mat.inv()
scale=math.lcm(*[int(q.q) for q in mi])
left=(scale*mi).tolist()
assert scale and sp.Matrix(left)*mat==scale*sp.eye(8)
template=(native/'Precondition.lean').read_text()
lft=arr(arr(it(int(x)) for x in row) for row in left)
template=re.sub(r'^def intScale.*$',f'def intScale : Int := {it(scale)}',template,flags=re.M)
template=re.sub(r'^def rawLeft.*$',f'def rawLeft : Array (Array Int) := {lft}',template,flags=re.M)
put(template,'D13Precondition')
