from pathlib import Path
from itertools import combinations
from size_packed import archive
S=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'
ts=[''.join(map(str,s)) for s in combinations(range(1,7),4)]
def output(name,imps,lines):
 (S/(name+'.lean')).write_text('module\n\n'+'\n'.join('public import RKCert.ReviewedNative.'+i for i in imps)+'\n\n@[expose] public section\nnamespace RKResearch.Certified.Graded.IntegralWord.PackedCuts\nopen IntegerPolyRootReplay IntegerPolyRootReplay.Packing ShiftedWords GradedPathHeight\n\n'+'\n'.join(lines)+'\n\nend RKResearch.Certified.Graded.IntegralWord.PackedCuts\n')
for gi,label in enumerate('ABC'):
 q=ts[5*gi:5*gi+5];r=['variable {K : Type*} [Field K] [CharZero K]','']
 for t in q:
  a=' '.join(t);u=archive['rawResultantIntegerUnit'][t]
  r+=['theorem candidates'+t+' (g : K) (strict : g≠0) (tall : L g≠0)',
   '    (h : projection g '+a+'=0) : candidate g := by',
   '  rw [factored'+t+'] at h',
   '  exact candidates_of_gate g strict tall '+str(u)+' (by decide) f'+t+' (by decide) h','']
 output('SDIRK8CutCandidates'+label,['SDIRK8CutFactorGuard']+['SDIRK8CutPacked'+t for t in q],r[:-1])
r=['/-! A strict diagonal at depth at most seven must vanish at one of the ten',
   'original explicitly exposed integer polynomials. The ordered-field corollary',
   'in particular excludes every negative true diagonal. -/','',
   'variable {K : Type*} [Field K] [CharZero K]','',
   'theorem retained_of_shallow {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I K} {b : I→K}',
   '    (ho : HasOrder 8 A b) (width : Fintype.card I≤10) (g : K) (strict : g≠0)',
   '    (short : ∀ j,¬ Steps (edgeMatrix A g) b 8 j) : candidate g := by',
   '  obtain ⟨tall,q,m,h⟩ := true_finite_projection ho width g short',
   '  simp only [layouts,List.mem_cons,List.not_mem_nil,or_false] at m',
   '  rcases m with '+'|'.join(['rfl']*15)]
for t in ts:r+=['  · exact candidates'+t+' g strict tall h']
r+=['',
    'theorem all_retained_alternate : retained.all strictAlternation=true := by decide',
    '',
    'theorem candidate_positive {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]',
    '    (x : F) (h : candidate x) : 0<x := by',
    '  by_contra! nonpos',
    '  obtain ⟨p,mem,z⟩ := h',
    '  exact strictAlternation_sound x nonpos p (List.all_eq_true.mp all_retained_alternate p mem) z',
    '',
    'theorem genuine_eight_steps_of_negative {F I : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]',
    '    [Fintype I] [DecidableEq I] {A : Matrix I I F} {b : I→F} (ho : HasOrder 8 A b)',
    '    (width : Fintype.card I≤10) (g : F) (neg : g<0) : ∃ j, Steps (edgeMatrix A g) b 8 j := by',
    '  by_contra! nothere',
    '  exact (not_lt_of_ge neg.le) (candidate_positive g (retained_of_shallow ho width g neg.ne nothere))']
output('SDIRK8TenCutFactors',['SDIRK8CutCandidatesA','SDIRK8CutCandidatesB','SDIRK8CutCandidatesC','SDIRK8TrueCutProjection','IntegerHornerOrderedGuard'],r)
