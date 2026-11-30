module
public import SDIRKSevenExactCrossContacts
public import SDIRKSevenRearNoClones
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch
open RKResearch.Certified.Graded
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

def rearGhostCubic (v : K) : K := v^3-4*v^2-v+2

structure TerminalGhostPhase (γ : K) (A : Matrix (Fin 8) (Fin 8) K) (b : Fin 8→K) : Prop where
  liveTap : A 6 5≠0
  adjointCancel : A 6 5*b 6+A 7 5*b 7=0
  clock : reflectedClock A 5=γ*(1+2*rearFirstGap γ A)
  cubic : rearGhostCubic (rearFirstGap γ A)=0

omit [CharZero K] in
private theorem no_silent_third_last_axis (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (b5 : b 5=0) (a65 : A 6 5=0) (a75 : A 7 5=0) : False := by
  let f := SDIRKSix.coord (5:Fin 8) (K:=K)
  have hn (i : Fin 8) : A i i≠0 := hd i ▸ hγ
  have hA : mat A f=γ • f := by
    change mat A (SDIRKSix.coord 5)=γ • SDIRKSix.coord 5
    rw [mat_coord_third_last ha hd,a65,a75,zero_smul,zero_smul,add_zero,add_zero]
  have hR : volterra A f=-(γ^2) • f := by
    change diag (nodes A) (mat A f)-mat A (diag (nodes A) f)-mat A (mat A f)=_
    rw [hA]
    have hC : diag (nodes A) f=nodes A 5 • f := SDIRKSix.diag_coord _ _
    rw [hC,map_smul,map_smul,map_smul,hC,hA]
    ext i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have test (k : Nat) : probe A b k f=0 := by
    change probe A b k (SDIRKSix.coord 5)=0
    rw [SDIRKSix.probe_coord,b5,zero_mul]
  have e := congrFun (actual_invisible_eigen_zero ho ha hn hR test) 5
  simp [f,SDIRKSix.coord] at e

/-- The literal last three slots with a zero b₅. The native raw D₃
identity first earns the reflected third coordinate, then D₂ earns the
cubic. No division by b₅ or assumption of reverse order occurs. -/
theorem actual_terminal_ghost_phase (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (b5 : b 5=0) : TerminalGhostPhase γ A b := by
  let δ := nodes A 7-nodes A 6
  let κ := γ^2+2*γ*δ-δ^2
  let y := reflectedClock A
  let r := reflectedD₂ A b
  let d := A 6 5*b 6*δ
  have hn (i : Fin 8) : A i i≠0 := hd i ▸ hγ
  obtain ⟨b7,b6,_,ne,_⟩ := terminal_chronology ho ha hd hγ
  have dn : δ≠0 := sub_ne_zero.mpr ne
  have adj := actual_adjoint_clock ho ha hn 5
  rw [adjoint_at_third_last ha hd,b5,mul_zero,zero_add,zero_mul] at adj
  have a65 : A 6 5≠0 := by
    intro e
    have e' := adj
    rw [e,zero_mul,zero_add] at e'
    exact no_silent_third_last_axis ho ha hd hγ b5 e ((mul_eq_zero.mp e').resolve_right b7)
  have dz : d≠0 := mul_ne_zero (mul_ne_zero a65 b6) dn
  obtain ⟨y7,y6⟩ := reflected_terminal_clocks ho ha hd hγ
  obtain ⟨r7,r6⟩ := reflectedD₂_terminal_reads ho ha hd hγ
  change y 7=γ at y7
  change y 6=γ+δ at y6
  change r 7=b 7*γ^2 at r7
  change r 6=b 6*κ at r6
  have r5 : r 5=2*d := by
    change reflectedStageRow A b 1 5=2*d
    rw [reflectedStageRow_one_apply,adjoint_at_third_last ha hd,diag_apply,diag_apply,diag_apply,b5]
    simp only [zero_mul,mul_zero,zero_add,sub_zero]
    change 2*(A 6 5*(b 6*y 6)+A 7 5*(b 7*y 7))=2*d
    rw [y6,y7]
    dsimp only [d]
    linear_combination (2*γ)*adj
  have d3 : reflectedD₃ A b 5=3*d*(2*γ+δ) := by
    rw [reflectedD₃_apply,adjoint_at_third_last ha hd,b5]
    simp only [zero_mul,mul_zero,zero_add,sub_zero]
    change 3*(A 6 5*(b 6*(y 6)^2)+A 7 5*(b 7*(y 7)^2))=_
    rw [y6,y7]
    dsimp only [d]
    linear_combination (3*γ^2)*adj
  have ar : mat A.transpose r 5=d*(4*γ-δ) := by
    rw [adjoint_at_third_last ha hd,r5,r6,r7]
    dsimp only [d,κ]
    linear_combination γ^2*adj
  have m := congrFun (actual_D₃_mixed ho ha hd hγ) 5
  change reflectedD₃ A b 5=y 5*r 5+mat A.transpose r 5 at m
  rw [d3,r5,ar] at m
  have y5f : (2*d)*(y 5-(γ+2*δ))=0 := by linear_combination -m
  have y5 := sub_eq_zero.mp ((mul_eq_zero.mp y5f).resolve_left (mul_ne_zero (by norm_num) dz))
  have clock := congrFun (actual_D₂_clock ho ha hd hγ) 5
  change γ^2*(y 5*r 5-γ*r 5)=κ*(mat A.transpose r 5-γ*r 5) at clock
  rw [y5,r5,ar] at clock
  have pr : d*(4*γ^2*δ-κ*(2*γ-δ))=0 := by linear_combination clock
  have q := (mul_eq_zero.mp pr).resolve_left dz
  let v := rearFirstGap γ A
  have dp : δ=γ*v := by
    change δ=γ*(δ/γ)
    field_simp [hγ]
  have pen : y 5=γ*(1+2*v) := by rw [y5,dp]; ring
  dsimp only [κ] at q
  rw [dp] at q
  have eq : γ^3*rearGhostCubic v=0 := by unfold rearGhostCubic; linear_combination -q
  exact ⟨a65,adj,pen,(mul_eq_zero.mp eq).resolve_left (pow_ne_zero 3 hγ)⟩

#print axioms actual_terminal_ghost_phase
end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
