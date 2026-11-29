"""Replace large conjunction reductions by separate kernel checks with the same receipt."""
from itertools import product
from pathlib import Path
import sys
folder=Path(sys.argv[1])
words=[''.join(w) for n in range(6) for w in product('XL',repeat=n)]
j=int(sys.argv[2])
w=words[j]
wl='['+','.join('true' if c=='L' else 'false' for c in w)+']'
prefix=folder/f'Word{j:02d}.lean'
full=prefix.read_text()
s=full[:full.index(f'theorem wordRec{j:02d}_ok')]
s+='set_option linter.unusedSimpArgs false\n'
r=f'wordRec{j:02d}'; p=f'wordPay{j:02d}'
def proof_group(name,n,predicate):
    out=''
    for i in range(n):
        out+=f'private theorem {name}_{i:02d} : '+predicate(str(i))+'=true := by decide +kernel\n'
    out+=f'private theorem {name} (i : Nat) (hi : i<{n}) : '+predicate('i')+'=true := by\n'
    out+='  have hc : '+' ∨ '.join(f'i={i}'for i in range(n))+' := by omega\n'
    out+='  rcases hc with '+'|'.join('rfl'for _ in range(n))+'\n'
    out+=''.join(f'  · exact {name}_{i:02d}\n'for i in range(n))
    return out
s+=proof_group(r+'_read',20,lambda i:
    f'checkRec (lTerms memo supports {wl} {i}) (memo (true::{wl}) {i}) '
    f'(({r})[{i}]?.getD recipeDefault)')
s+=f'''theorem {r}_ok : weightedStep memo supports {wl} {r}=true :=
  List.all_eq_true.mpr (fun i hi=>{r}_read i (List.mem_range.mp hi))
'''
groups=[
 ('short', len(w)<=3,11-len(w),lambda i:f'sourceShort memo {wl} {i}'),
 ('six',len(w)<=4 or w.startswith('X'),2,lambda i:f'sourceMode memo forms {wl} {i}'),
 ('seven',len(w)<=4,4,lambda i:f'sourceMode memo forms {wl} (fourModes {i})'),
 ('pair',len(w)==4,2,lambda i:f'sourcePair memo forms {wl} {i}'),
]
for name,active,n,expr in groups:
 if active:
  s+=proof_group(p+'_'+name,n,lambda i:
   f'checkRec ({expr(i)}) zeroRead (({p}.{name})[{i}]?.getD recipeDefault)')
test=[f'List.length ({wl}:Word)≤3',
      f'List.length ({wl}:Word)≤4 ∨ ({wl}:Word).head?≠some true',
      f'List.length ({wl}:Word)≤4',f'List.length ({wl}:Word)=4']
s+=f'theorem {p}_ok : checkPay memo forms {wl} {p}=true := by\n'
for q,(name,active,n,_) in enumerate(groups):
 s+=f'  have g{q} : '+('' if active else '¬(')+test[q]+('' if active else ')')+' := by decide\n'
s+='  simp only [checkPay,Bool.and_eq_true,'+','.join(('ite_eq_left ' if a else 'ite_eq_right ')+f'g{i}'for i,(_,a,_,_)in enumerate(groups))+']\n'
out=[f'List.all_eq_true.mpr (fun i hi=>{p}_{nm} i (List.mem_range.mp hi))' if active else 'True.intro'
 for nm,active,_,_ in groups]
s+='  exact ⟨⟨⟨'+out[0]+','+out[1]+'⟩,'+out[2]+'⟩,'+out[3]+'⟩\n'
s+='\nend\nend ERK12Native.Attach\n'
Path(sys.argv[3]).write_text(s)
