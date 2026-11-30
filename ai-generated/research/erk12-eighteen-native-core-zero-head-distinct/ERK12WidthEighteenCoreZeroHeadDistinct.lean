module
public import ERK12WidthEighteenPrefixTwoReads

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- At two actually measured rows with the same clock, local E6
surjectivity forces distinct head values when the invariant
core is zero. No assumption about how those rows first arose. -/
theorem actual_core_zero_distinct_same_clock_head_reads
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b) (cut : Fin 18)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K ∙ η)
    {r : ℕ} {w : Fin 18 → K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    (zeroCore : sharpRawAnchoredBalanced A b=⊥)
    {i j : Fin 18} (ie : i < cut) (je : j < cut) (off : i≠j)
    (clock : nodes A i=nodes A j) :
    w i≠w j := by
  let S : Finset (Fin 18) := {i,j}
  let R := restrictStageColumns (K:=K) S
  let ν : S → K := fun k=>if k.val=i then 0 else 1
  have whole : (treeSpace A 6).map R=⊤ := by
    apply actual_sharp_fibre_E6_restriction_full strict ho f6 S (a:=reflectedClock A i)
    intro l mem
    change l∈({i,j}:Finset (Fin 18)) at mem
    rcases Finset.mem_insert.mp mem with eq|eq
    · subst l; rfl
    · have ji : l=j := Finset.mem_singleton.mp eq
      subst l
      change (1:K)-nodes A j=1-nodes A i
      rw [clock]
  have yes : ν∈(treeSpace A 6).map R := by
    rw [whole]
    exact Submodule.mem_top
  obtain ⟨v,grade,read⟩ := yes
  let a : S := ⟨i,by simp [S]⟩
  let d : S := ⟨j,by simp [S]⟩
  have va := congrFun read a
  have vd := congrFun read d
  change v i=(if i=i then 0 else 1) at va
  change v j=(if j=i then 0 else 1) at vd
  rw [ite_eq_left rfl] at va
  rw [ite_eq_right (Ne.symm off)] at vd
  let x := clockLabel (nodes A) i
  let L := sharpPrefixFibreRead A cut x
  have slot := actual_all_raw_prefix_local_two_read_span strict ho f6 allRaw cut late line head x
  have sees : L v∈((sharpRawAnchoredBalanced A b).map L ⊔ K ∙ L 1) ⊔ K ∙ L w :=
    slot (Submodule.mem_map_of_mem grade)
  rw [zeroCore,Submodule.map_bot,bot_sup_eq] at sees
  obtain ⟨e,hE,f,hF,rep⟩ := Submodule.mem_sup.mp sees
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hE
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hF
  let I : ClockFiber (nodes A) x := ⟨i,rfl⟩
  let J : ClockFiber (nodes A) x := ⟨j,Subtype.ext clock.symm⟩
  have p := congrFun rep I
  have q := congrFun rep J
  change (s • L 1+t • L w) I=L v I at p
  change (s • L 1+t • L w) J=L v J at q
  simp only [L,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sharpPrefixFibreRead_apply,
    ite_eq_left (show I.val < cut from ie),Pi.one_apply,mul_one] at p
  simp only [L,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sharpPrefixFibreRead_apply,
    ite_eq_left (show J.val < cut from je),Pi.one_apply,mul_one] at q
  change s+t*w i=v i at p
  change s+t*w j=v j at q
  rw [va] at p
  rw [vd] at q
  intro eq
  rw [eq] at p
  exact zero_ne_one (p.symm.trans q)

#print axioms actual_core_zero_distinct_same_clock_head_reads

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
