"""Tie the fifteen signed words to the finite original two-ended stencil."""
from pathlib import Path
import sys
p=Path(sys.argv[1]); s=['N','C','']; mids=[('Mass',''),('Clock','C'),('Strict','N')]
seen=sorted({f+m+r for f in s for r in s for _,m in mids})
im=['SDIRK8RegularWordBilinear',*['SDIRK8'+('MarkedCell'+w if 'N'in w else 'RegularWordCell'+(w or 'Empty'))for w in seen]]
parts=['module\n',''.join('public import RKCert.ReviewedNative.'+k+'\n'for k in im),'import Mathlib.Tactic.FinCases\n','@[expose] public section','namespace RKResearch.Certified.Graded.DepthNine.RegularClock','open DepthEight.MarkedCell DepthEight.Accelerated ShiftedWords\n']
def word(w):return '['+','.join('.hop g'if x=='N'else'.mark 0'for x in w)+']'
for nm,m in mids:
 data=[[(s[j]+m+s[i]) or 'Empty'for j in range(3)]for i in range(3)]
 parts.append('def cells'+nm+' : Fin 3→Fin 3→Cell := !['+',\n    '.join('!['+','.join('data'+w for w in row)+']'for row in data)+']\n')
 parts.append(f'''theorem native{nm} {{K : Type*}} [Field K] [CharZero K] (g U V : K) (i j : Fin 3) :
    40320*rawCells g (g*U) (g*V) {word(m)} i j=g^6*value (cells{nm} i j) g U V := by
  fin_cases i <;> fin_cases j''')
 for row in data:
  for w in row:parts.append('  · exact cell'+w+' g U V')
 parts.append('')
parts+=['end RKResearch.Certified.Graded.DepthNine.RegularClock',''];n='SDIRK8RegularCompleteCellTables';(p/(n+'.lean')).write_text('\n'.join(parts))
