import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from generated_lean import write_generated

from physical_interval import *
W=100;P=DIR/'guard-source';P.mkdir(exist_ok=True)
def put(n,t):write_generated((P/(n+'.lean')), '\n'.join(t)+'\n')
for start in range(0,N,W):
 z=start//W
 out=['import ShortKernelBase','namespace ERKPhysical',f'def datum{z} : Nat → ERKShort.Box']
 for j,a in enumerate(rows[start:start+W]):out.append(f' | {j} => ⟨{M.it(a.l)}, {M.it(a.h)}⟩')
 out+=[' | _ => ⟨0,0⟩','end ERKPhysical'];put(f'PhData{z:02}',out)
names=[f'PhData{z:02}'for z in range((N+W-1)//W)]
t=['import PhysicalProgram']+['import '+z for z in names]+['namespace ERKPhysical','open ERKShort',f'def dbox (i : Nat) : Box := match i/{W} with']+[f' | {k} => datum{k} (i%{W})'for k in range(len(names))]+[' | _ => ⟨0,0⟩','''def qc (i l : Nat) : Int × Nat := if i<1304 then shortQ[l]! else lit[l]!
def varBox (l : Nat) : Box := let c:=shortCenter[l]!; ⟨c-(2:Nat)^70,c+(2:Nat)^70⟩
def opGuard (f l r i : Nat) : Option Box := do
  match f with
  | 0 => do
    guard (l<(if i<1304 then shortQ.size else lit.size))
    let (n,d):=qc i l;guard (0<d);pure (Box.literal n d)
  | 1 => do guard (l<8);pure (varBox l)
  | 2 => do guard (l<i && r<i);pure ((dbox l).add (dbox r))
  | 3 => do guard (l<i);pure (dbox l).neg
  | 4 => do guard (l<i && r<i);pure ((dbox l).mul (dbox r))
  | 5 => do guard (l<i);(dbox l).inv?
  | _ => none
def line (i : Nat) : Option Box :=
  let cmd:=ERKPhysical.opcode i;opGuard (cmd/(16384*16384)) (cmd/16384%16384) (cmd%16384) i
def lineOK (i : Nat) := decide (line i=some (dbox i))
def pageOK (a n : Nat) := (List.range n).all (fun j=>lineOK (a+j))
end ERKPhysical'''];put('PhGuardBase',t)
for start in range(0,N,W):
 k=start//W;put(f'PhChecked{k:02}',['import PhGuardBase','namespace ERKPhysical','set_option maxHeartbeats 0','set_option maxRecDepth 30000',f'theorem g{k} : pageOK {start} {min(W,N-start)}=true := by decide +kernel','end ERKPhysical'])
t=['import PhChecked'+f'{i:02}'for i in range(len(names))]+['namespace ERKPhysical','set_option maxRecDepth 50000','set_option maxHeartbeats 0','''private theorem lookup_ok {a n i : Nat} (h:pageOK a n=true) (lo:a≤i) (hi:i<a+n) : line i=some (dbox i) := by
  have q:=List.all_eq_true.mp h (i-a) (List.mem_range.mpr (by omega))
  change lineOK (a+(i-a))=true at q
  rw [show a+(i-a)=i by omega] at q;exact of_decide_eq_true q
''',f'theorem all_guard (i : Nat) (hi : i<{N}) : line i=some (dbox i) := by']
for k in range(len(names)):
 if k<len(names)-1:t+=[f'  by_cases h{k} : i<{(k+1)*W}',f'  · exact lookup_ok g{k} (by omega) (by omega)']
 else:t.append(f'  exact lookup_ok g{k} (by omega) (by omega)')
t+=['theorem raw_bush_guard : (dbox idBush).lo*10^8 > (-521:Int)*ERKShort.U ∧',
'    (dbox idBush).hi*10^8 < (-520:Int)*ERKShort.U := by decide +kernel','#print axioms all_guard','#print axioms raw_bush_guard','end ERKPhysical'];put('PhAll',t)
