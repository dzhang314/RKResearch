module
public import ERK12NativeLiteralFreeScalarSurjection
public import ERK12NativeCommonConsecutiveOpeningsPoleExit

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial CardinalPair
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- Two adjacent true openings on the same calibrated fixed
weight are incompatible. The first advances a constant flag
plus two independent free axes into the affine one-free room.
The second advances the constant one-free room into an affine
full-support room. All required inverse values are earned by
equality of dimensions of the paid original primitive maps. -/
theorem fixed_two_consecutive_paid_openings_false
    (M : Finset K) (five : M.card=5) (model : ∀ x∈M,originalLobattoClockD x=0)
    (x0 : ∀ x∈M,x≠0) {γ α : K} (γM : γ∈M) (αM : α∈M) (apart : α≠γ)
    (z : K→K) (zn : ∀ x∈M,z x≠0)
    (first : ∀ f P : K[X],f.natDegree≤5 → f.eval 0=0 → P.natDegree≤0 →
      (∀ x∈M,x≠γ → x≠α → f.eval x=z x*P.eval x) →
      ∃ T : K[X],T.natDegree≤1 ∧
        ∀ x∈M,x≠γ → (primitive f).eval x=z x*T.eval x)
    (second : ∀ f P : K[X],f.natDegree≤5 → f.eval 0=0 → P.natDegree≤0 →
      (∀ x∈M,x≠γ → f.eval x=z x*P.eval x) →
      ∃ T : K[X],T.natDegree≤1 ∧ ∀ x∈M,(primitive f).eval x=z x*T.eval x) :
    False := by
  let F : Finset K := {α,γ}
  let G : Finset K := {γ}
  have Fm : F⊆M := by
    intro x hx
    rcases Finset.mem_insert.mp hx with w|w
    · exact w.symm ▸ αM
    · exact (Finset.mem_singleton.mp w).symm ▸ γM
  have Gm : G⊆M := fun _ hx=>(Finset.mem_singleton.mp hx).symm ▸ γM
  have F2 : F.card=2 := by
    change (insert α ({γ}:Finset K)).card=2
    rw [Finset.card_insert_of_notMem (by simpa using apart),Finset.card_singleton]
  have G1 : G.card=1 := Finset.card_singleton _
  have roomF : 0<(M \ F).card := by rw [Finset.card_sdiff_of_subset Fm,five,F2]; decide
  have roomG : 0<(M \ G).card := by rw [Finset.card_sdiff_of_subset Gm,five,G1]; decide
  have apartF (x : K) (xγ : x≠γ) (xα : x≠α) : x∉F := by
    intro hx
    exact (Finset.mem_insert.mp hx).elim xα (fun h=>xγ (Finset.mem_singleton.mp h))
  have apartG (x : K) (xγ : x≠γ) : x∉G := fun h=>xγ (Finset.mem_singleton.mp h)
  have firstWrap (f P : K[X]) (fd : f.natDegree≤5) (f0 : f.eval 0=0) (pd : P.natDegree≤0)
      (read : ∀ x∈M,x∉F → f.eval x=z x*P.eval x) :
      ∃ T : K[X],T.natDegree≤1 ∧ ∀ x∈M,x∉G → (primitive f).eval x=z x*T.eval x := by
    obtain ⟨T,Td,pays⟩ := first f P fd f0 pd (fun x xm h g=>read x xm (apartF x h g))
    exact ⟨T,Td,fun x xm h=>pays x xm (fun e=>h (Finset.mem_singleton.mpr e))⟩
  have secondWrap (f P : K[X]) (fd : f.natDegree≤5) (f0 : f.eval 0=0) (pd : P.natDegree≤0)
      (read : ∀ x∈M,x∉G → f.eval x=z x*P.eval x) :
      ∃ T : K[X],T.natDegree≤1 ∧
        ∀ x∈M,x∉(∅:Finset K) → (primitive f).eval x=z x*T.eval x := by
    obtain ⟨T,Td,pays⟩ := second f P fd f0 pd (fun x xm h=>read x xm (apartG x h))
    exact ⟨T,Td,fun x xm _=>pays x xm⟩
  obtain ⟨e,E,ed,e0,Ed,ee,ei⟩ := literal_anchored_free_flag_interface_surjective M F G five x0
    Fm z z 0 1 roomF (fun x xm _=>zn x xm) (by omega) firstWrap 0 (by simp) (fun _=>1)
  have onto := literal_anchored_free_flag_interface_surjective M G (∅:Finset K) five x0
    Gm z z 0 1 roomG (fun x xm _=>zn x xm) (by rw [G1,Finset.card_empty]) secondWrap
  obtain ⟨f,A,fd,f0,Ad,ff,fi⟩ := onto 1 (by simp) (fun _=>0)
  obtain ⟨g,B,gd,g0,Bd,gg,gi⟩ := onto X (by simp) (fun _=>0)
  have eRead (x : K) (xm : x∈M) : (primitive e).eval x=(if x=γ then 1 else 0) := by
    by_cases eq : x=γ
    · subst x
      rw [ee γ xm,dite_eq_left (Finset.mem_singleton_self γ : γ∈G),ite_eq_left rfl]
    · rw [ee x xm,dite_eq_right (apartG x eq),ite_eq_right eq,eval_zero,mul_zero]
  have fRead (x : K) (xm : x∈M) : (primitive f).eval x=z x := by
    rw [ff x xm,dite_eq_right (Finset.notMem_empty x),eval_one,mul_one]
  have gRead (x : K) (xm : x∈M) : (primitive g).eval x=x*z x := by
    rw [gg x xm,dite_eq_right (Finset.notMem_empty x),eval_X,mul_comm]
  have constant (P : K[X]) (pd : P.natDegree≤0) (x : K) : P.eval x=P.coeff 0 := by
    conv_lhs => rw [eq_C_of_natDegree_eq_zero (Nat.le_antisymm pd (Nat.zero_le _))]
    rw [eval_C]
  have eOld (x : K) (xm : x∈M) (xγ : x≠γ) (xα : x≠α) :
      e.eval x=E.coeff 0*z x := by rw [ei x xm (apartF x xγ xα),constant E Ed x,mul_comm]
  have fOld (x : K) (xm : x∈M) (xγ : x≠γ) : f.eval x=A.coeff 0*z x := by
    rw [fi x xm (apartG x xγ),constant A Ad x,mul_comm]
  have gOld (x : K) (xm : x∈M) (xγ : x≠γ) : g.eval x=B.coeff 0*z x := by
    rw [gi x xm (apartG x xγ),constant B Bd x,mul_comm]
  obtain ⟨k,k0,shape⟩ := consecutive_paid_inverse_reads_force_cardinal_profile M five model x0
    γM αM apart z zn f g e fd gd ed f0 g0 e0 fRead gRead eRead
    (A.coeff 0) (B.coeff 0) (E.coeff 0) fOld gOld eOld
  exact consecutive_openings_cardinal_profile_pole_false M five model x0 γM z f fd f0 fRead
    (A.coeff 0) fOld k k0 shape

#print axioms fixed_two_consecutive_paid_openings_false
end
end RKResearch.Certified.Graded.ERK12
end
