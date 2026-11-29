"""Partition the generated old-bank equality checks into independently replayable units."""
from pathlib import Path
import sys
src=Path(sys.argv[1]).read_text()
out=Path(sys.argv[2])
out.mkdir(parents=True,exist_ok=True)
head=src[src.index('namespace RKResearch'):src.index('abbrev V8old')]
end='\nend\nend RKResearch.Certified.Graded.DIRK13Old\n'
a=src.index('theorem norm_A_power0')
b=src.index('theorem norm_decode_power')
c=src.index('theorem norm_copyEval0')
d=src.index('#print axioms')
data=src[:a].replace('  fin_cases i <;> fin_cases j <;> norm_num [normA] at *',
                      '  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [Fin.lt_def] at hij')
parts={
    'D13OldBankData':data+'#print axioms literal_old_poles\n'+end,
    'D13OldBankActions':'import D13OldBankData\n\n'+head+src[a:b]+
        '#print axioms norm_A_power4\n#print axioms norm_A_mode1\n'+end,
    'D13OldBankDecodeModes':'import D13OldBankData\n\n'+head+src[src.index('def dMode', b):c]+
        '#print axioms norm_decode_mode2\n'+end,
    'D13OldBankCopies':'import D13OldBankData\n\n'+head+src[c:d]+
        '#print axioms norm_copyJ7\n'+end,
    'D13OldBankRaw':'import D13OldBankActions\nimport D13OldBankDecode\nimport D13OldBankCopies\n',
}
body = src[src.index('  funext j', b):src.index('def dMode', b)].replace(
    '  fin_cases i <;> fin_cases j <;>', '  fin_cases j <;>')
for group in range(3):
    key = f'D13OldBankDecodePower{group}'
    chk = []
    for k in range(2*group,2*group+2):
        chk.append(f'theorem norm_decode_power{k} (z : ℝ) (P0 : OldPoles z) :\n'
                   f'    normD z *ᵥ (normC z)^{k} = Pi.single ({k}:Fin 6) 1 := by\n'+body)
    parts[key] = 'import D13OldBankData\n\n'+head+''.join(chk)+end
parts['D13OldBankDecode'] = ''.join(f'import D13OldBankDecodePower{j}\n' for j in range(3)) + (
    'import D13OldBankDecodeModes\n\n'+head+src[b:src.index('  funext j', b)] +
    '  fin_cases i\n'+''.join(f'  · exact norm_decode_power{k} z P0\n' for k in range(6))+
    '\n#print axioms norm_decode_power\n'+end)
cop = [src.index(f'theorem norm_copyEval{k}') for k in (0,5,7)] + [d]
for j,k in enumerate((0,5,7)):
    key = f'D13OldBankCopy{k}'
    parts[key] = 'import D13OldBankData\n\n'+head+src[cop[j]:cop[j+1]] + (
        f'#print axioms norm_copyJ{k}\n'+end)
parts['D13OldBankCopies'] = ''.join(f'import D13OldBankCopy{k}\n' for k in (0,5,7))
for n,s in parts.items():
    (out/(n+'.lean')).write_text(s)
