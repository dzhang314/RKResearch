module

public import ERK12WidthEighteenAffineTerminalContacts
public import ERK12WidthEighteenTerminalPairProjection
public import ERKLastTwoPairFold

@[expose] public section

/-! # Every assignment of the sixteen retained numerical reads is paid -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Under genuine nonalignment, strict ordinary order twelve, and
minimum pure sextic rank, the original last-two projection of the
dual is full unless there is already an aligned tableau. Consequently
the literal first sixteen coordinates identify the entire E9 room,
and every assignment to them occurs. This is the physical prefix,
not a reordering of selected phase representatives. -/
theorem actual_width_eighteen_ninth_prefix_free
    (floor : OrdinaryElevenNoWidthSixteen K)
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (no : ¬AlignedOrdinaryTwelveWidthEighteen K) :
    ∃ R : treeSpace A 9 ≃ₗ[K] (Fin 16 → K), ∀ (v : treeSpace A 9) i,
      R v i=v.val (pairIn i) := by
  classical
  let E := treeSpace A 9
  let p := penultimate18
  let t := Fin.last 17
  obtain ⟨off,_,a,ai,ap⟩ := actual_width_eighteen_nonalignable_terminal_contacts strict ho no
  obtain ⟨d,di,dp,dt⟩ :=
    actual_width_eighteen_nonunit_terminal_projection floor strict ho off
  have nz : firstSeed A b≠0 := fun z=>no ⟨A,b,strict,ho,z⟩
  let Q : E →ₗ[K] (Fin 16 → K) :=
    (LinearMap.funLeft K K (pairIn : Fin 16 → Fin 18)).comp E.subtype
  have qAt (v : E) (i : Fin 16) : Q v i=v.val (pairIn i) := rfl
  have inj : Function.Injective Q := by
    apply (injective_iff_map_eq_zero Q).mpr
    intro v hz
    have early (i : Fin 18) (h : i.val<16) : v.val i=0 := by
      let j : Fin 16 := ⟨i.val,h⟩
      have e : pairIn j=i := Fin.ext rfl
      have q := congrFun hz j
      simpa only [qAt,e,Pi.zero_apply] using q
    have pt : p≠t := by decide
    have form : v.val=v.val p • coordinate (K:=K) p+v.val t • coordinate t := by
      funext i
      by_cases eP : i=p
      · subst i
        simp [coordinate,pt]
      · by_cases eT : i=t
        · subst i
          simp [coordinate,pt.symm]
        · have nP : i.val≠16 := fun z=>eP (Fin.ext z)
          have nT : i.val≠17 := fun z=>eT (Fin.ext z)
          have lim := i.isLt
          simp [coordinate,eP,eT,early i (by omega)]
    have measure (r : Fin 18 → K) (hr : r∈annih E) :
        v.val p*r p+v.val t*r t=0 := by
      have eq : row r v.val=0 := mem_annih.mp hr _ v.property
      calc
        _ = row r (v.val p • coordinate (K:=K) p+v.val t • coordinate t) := by
          simp only [map_add,map_smul,row_coordinate,smul_eq_mul]
        _ = row r v.val := congrArg (row r) form.symm
        _ = 0 := eq
    have vt : v.val t=0 := by
      have m := measure d di
      rw [show d p=0 from dp,mul_zero,zero_add] at m
      exact (mul_eq_zero.mp m).resolve_right dt
    have vp : v.val p=0 := by
      have m := measure a ai
      rw [vt,zero_mul,add_zero] at m
      exact (mul_eq_zero.mp m).resolve_right ap
    apply Subtype.ext
    change v.val=0
    rw [form,vp,vt,zero_smul,zero_smul,zero_add]
  have ranks : finrank K E=finrank K (Fin 16 → K) := by
    rw [Module.finrank_fin_fun]
    exact (actual_minimum_nonaligned_clock_tight strict ho f6 nz).rankNine
  exact ⟨LinearMap.linearEquivOfInjective Q inj ranks,qAt⟩

#print axioms actual_width_eighteen_ninth_prefix_free

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
