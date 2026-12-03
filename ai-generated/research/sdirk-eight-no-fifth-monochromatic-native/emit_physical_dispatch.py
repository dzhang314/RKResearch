from emit_chambers import used,uniq,lookup
from emit_local import save,words,site
from itertools import permutations
for m in range(1,7):
 ans='variable {K : Type*} [Field K] [CharZero K]\n'; pages=set();wp=set()
 for extra in range(1,7):
  if m==extra:continue
  M=set(range(1,7))-{m};D=M-{extra};tag=lambda it: ''.join(map(str,sorted(it))); n=lookup[tag(D)+':'+tag(M)]
  _,tree=next(z for z in uniq.values() if z[0]==n);W=sorted({w for w,_ in used(tree)})
  pages.add(n);wp.update(words.index(w)//8 for w in W)
  ans+='\ntheorem layout'+str(m)+str(extra)+' : Rejected K '+str(m)+' '+str(extra)+' := by\n  intro g clock root paid\n  apply chamber'+str(n)+' g clock root\n'
  for w in W:
   src=site(w);k=next(k for k in sorted(D) if int(w[0][-1])<k<int(w[1][0]))
   ans+='  · exact bridge'+src+' g clock (paid '+src+' '+str(k)+' (by decide))\n'
 save('SDIRK8NinthPhysicalLayouts'+str(m),['SDIRK8NinthScheduledInputs']+['SDIRK8NinthChamber'+str(i).zfill(2)for i in sorted(pages)]+['SDIRK8NinthPhysicalWords'+str(i) for i in sorted(wp)],ans)
s='''
variable {K : Type*} [Field K] [CharZero K]

theorem all_layouts_rejected (m e : Fin 6) (diff : m≠e) : Rejected K (m.val+1) (e.val+1) := by
  fin_cases m <;> fin_cases e
'''
for i in range(1,7):
 for j in range(1,7):
  s+='  · '+('exact False.elim (diff rfl)' if i==j else 'exact layout'+str(i)+str(j))+'\n'
s+='''
/-- No actual width-ten order-eight tableau with no eight-edge output
walk can have five monochromatic interior heights, four of which have a
true singleton stage. This applies to every original assignment in the
coefficient field, including stage weights equal to zero. -/
theorem not_five_marked {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I K} {b : I→K}
    (ord : HasOrder 8 A b) (width : Fintype.card I≤10) (g : K) (nz : g≠0)
    (short : ∀ j,¬Steps (edgeMatrix A g) b 8 j) (D : Profile (edgeMatrix A g) b 7)
    (m e : Fin 6) (diff : m≠e) (clock : ℕ→K)
    (marks : ∀ r,0<r → r<7 → r≠m.val+1 → ∀ i,D.active i → D.level i=r → nodes A i=clock r)
    (cuts : ∀ r,0<r → r<7 → r≠m.val+1 → r≠e.val+1 → ∃ i,D.Alone r i) : False :=
  all_layouts_rejected m e diff g clock (marked_forces_ninth ord width g nz short D m e diff clock marks cuts)
    (actual_inputs ord g D clock _ _ marks cuts)
'''
save('SDIRK8NoFifthMonochromatic',['SDIRK8NinthPhysicalLayouts'+str(i)for i in range(1,7)],s)
from emit_local import S
p=S/'SDIRK8NoFifthMonochromatic.lean';p.write_text(p.read_text().replace('\n@[expose]','\nimport Mathlib.Tactic.FinCases\n\n@[expose]'))
