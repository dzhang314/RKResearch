from pathlib import Path
from itertools import combinations
from group_bezout import groups,a,old,sys,json
S=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'
def save(n,ims,b):
 (S/(n+'.lean')).write_text('module\n\n'+''.join('public import RKCert.ReviewedNative.'+i+'\n' for i in ims)+'\n@[expose] public section\nnamespace RKResearch.Certified.Graded.IntegralWord.PackedCuts\nopen IntegerPolyRootReplay IntegerPolyRootReplay.Packing RKCert.Portable.SDIRK8DepthSevenRealDiagonals ShiftedWords GradedPathHeight\n\n'+b.strip()+'\n\nend RKResearch.Certified.Graded.IntegralWord.PackedCuts\n')
key=lambda u:''.join(map(str,u))
a=json.loads((old/'candidates.json').read_text()); raw=a['rawResultantFactorization'];ns='ABCD'
pick={k:ns[[set('d'+str(i) for i in g) for g in groups].index(set(v)-{'g','L','d9'})] for k,v in raw.items()}
b="""
inductive FactorGroup where
  | A | B | C | D
deriving DecidableEq

def familyGroup : FactorGroup→List ZP
"""
b+='\n'.join('  | .'+n+' => ['+','.join('d'+str(i) for i in g)+']' for n,g in zip(ns,groups))
b+='\n\ndef groupExpr : FactorGroup→Expr\n'+'\n'.join('  | .'+n+' => group'+n for n in ns)
b+='\n\ndef layoutGroup : Layout→FactorGroup\n'+'\n'.join('  | ⟨'+','.join(k)+'⟩ => .'+v for k,v in pick.items())+'\n  | _ => .A\n'
b+='''
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem regular_factor (g : K) (c : FactorGroup) (live : Packing.read g (groupExpr c)≠0)
    {p : ZP} (m : p∈familyGroup c) : eval p g≠0 := by
  cases c with'''
for n,g in zip(ns,groups):
 gs=['d'+str(i) for i in g]
 b+='\n  | '+n+' =>\n    simp only [familyGroup,List.mem_cons,List.not_mem_nil,or_false] at m\n'
 b+='    rcases m with '+'|'.join(['rfl']*len(g))+'\n'
 if len(g)==1:
  b+='    exact live\n'
 else:
  b+='    all_goals\n      intro zero\n      apply live\n      simp only [groupExpr,group'+n+',Packing.read,zero,mul_zero,zero_mul]\n'
b+='''
def inGroup (c : FactorGroup) (f : List (ZP×ℕ)) :=
  f.all fun t=>decide (t.1=fg ∨ t.1=fL ∨ t.1=d9 ∨ t.1∈familyGroup c)

theorem group_of_gate (g : K) (nz : g≠0) (tall : L g≠0)
    (unit : ℤ) (hu : unit≠0) (c : FactorGroup) (f : List (ZP×ℕ)) (ok : inGroup c f=true)
    (h : Packing.read g (gate unit f)=0) : eval d9 g=0 ∨ Packing.read g (groupExpr c)=0 := by
  by_contra! none
  change (unit:K)*Packing.read g (productE f)=0 at h
  have nonzero : (unit:K)≠0 := by exact_mod_cast hu
  refine (mul_ne_zero nonzero (productE_nonzero g f ?_)) h
  intro t mem
  have b:=of_decide_eq_true (List.all_eq_true.mp ok t mem)
  rcases b with e|e|e|m
  · rw [e,fg_eval];exact nz
  · rw [e,fL_eval];exact neg_ne_zero.mpr tall
  · rw [e];exact none.1
  · exact regular_factor g c none.2 m
'''
save('SDIRK8RegionalFactors',['SDIRK8ResidualFactorGroups','SDIRK8TrueCutProjection'],b)
for j,sfx in enumerate('ABC'):
 b='variable {K : Type*} [Field K] [CharZero K]\n'
 for k in list(sorted(raw))[5*j:5*j+5]:
  b+='\ntheorem region'+k+' (g : K) (nz : g≠0) (tall : L g≠0) (z : projection g '+' '.join(k)+'=0) :\n    eval d9 g=0 ∨ Packing.read g (groupExpr .'+pick[k]+')=0 := by\n  exact group_of_gate g nz tall '+str(a['rawResultantIntegerUnit'][k])+' (by decide) .'+pick[k]+' f'+k+' (by decide) ((factored'+k+' g).symm.trans z)\n'
 save('SDIRK8RegionalQuartets'+sfx,['SDIRK8RegionalFactors','SDIRK8CutCandidates'+sfx],b)
b='''variable {K : Type*} [Field K] [CharZero K]

theorem region_at (g : K) (nz : g≠0) (tall : L g≠0) (q : Layout) (m : q∈layouts)
    (z : projection g q.a q.k q.l q.d=0) : eval d9 g=0 ∨ Packing.read g (groupExpr (layoutGroup q))=0 := by
  simp only [layouts,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with '''+'|'.join(['rfl']*15)+'\n'+'\n'.join('  · exact region'+k+' g nz tall z' for k in sorted(raw))+'''
theorem incompatible_groups (g : K) (c d : FactorGroup) (diff : c≠d) :
    ¬(Packing.read g (groupExpr c)=0 ∧ Packing.read g (groupExpr d)=0) := by
  cases c <;> cases d
'''
for i in range(4):
 for j in range(4):
  if i==j:b+='  · exact fun _=>diff rfl\n'
  elif i<j:b+='  · exact incompatible'+ns[i]+ns[j]+' g\n'
  else:b+='  · exact fun z=>incompatible'+ns[j]+ns[i]+' g z.symm\n'
save('SDIRK8RegionalIntersection',['SDIRK8RegionalQuartets'+s for s in 'ABC']+['SDIRK8ResidualFactor'+x+y for x,y in combinations('ABCD',2)],b)
