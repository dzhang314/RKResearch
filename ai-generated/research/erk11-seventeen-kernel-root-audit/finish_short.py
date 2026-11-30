import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from generated_lean import write_generated

from pathlib import Path
P=Path(__file__).resolve().parent/'short'
for i in range(8):
 write_generated((P/f'ShortFinal{i}.lean'), f'''import ShortKernelBase
namespace ERKShort
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem norm{i} : 2^40*off {i}<rad.natAbs ∧ 2^20*lip {i}<U.natAbs := by decide +kernel
end ERKShort
''')
s=[f'import ShortChecked{j:02}'for j in range(55)]+[f'import ShortFinal{i}'for i in range(8)]
s+=['namespace ERKShort','set_option maxRecDepth 50000','set_option maxHeartbeats 0','''private theorem of_page {a n i : Nat} (h : pageOK a n=true) (lo : a≤i) (hi : i<a+n) :
    line i = some (logged i) := by
  have hp:=List.all_eq_true.mp h (i-a) (List.mem_range.mpr (by omega))
  change lineOK (a+(i-a))=true at hp
  have hh : a+(i-a)=i := by omega
  rw [hh] at hp
  exact of_decide_eq_true hp

theorem all_registers (i : Nat) (hi : i<1304) : line i=some (logged i) := by''']
for j in range(55):
 n=min(24*(j+1),1304)
 if j<54:s+=[f'  by_cases h{j} : i<{n}',f'  · exact of_page page{j:02} (by omega) (by omega)']
 else:s.append(f'  exact of_page page{j:02} (by omega) (by omega)')
s+=['theorem every_norm (i : Nat) (hi : i<8) : 2^40*off i<rad.natAbs ∧ 2^20*lip i<U.natAbs := by']
for i in range(7):
 s += [f'  by_cases h{i} : i={i}',f'  · subst i; exact norm{i}']
s+=['  have h : i=7 := by omega','  subst i; exact norm7','#print axioms all_registers','#print axioms every_norm','end ERKShort','']
write_generated((P/'ShortTheorem.lean'), '\n'.join(s))
