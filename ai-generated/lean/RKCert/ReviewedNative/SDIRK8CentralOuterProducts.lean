module

public import RKCert.ReviewedNative.SDIRK8MiddleCancelledWords
public import RKCert.ReviewedNative.GradedRowSingletonPower

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.CentralPower
open GradedPathHeight GradedPathHeight.Words ShiftedWords
open scoped Matrix
variable {K : Type*} [Field K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem outer_live (F : Frame A b g) (D : Profile (edgeMatrix A g) b 8) (at4 : D.level F.extra=4) :
    (fw (edgeMatrix A g) 3 (1:Fin s→K)) (F.spine.node 3)≠0 ∧
      (bw (edgeMatrix A g) 3 b) (F.spine.node 5)≠0 := by
  obtain ⟨m,e,_,rest⟩:=F.fibres D
  have eq : m=(4:Fin 9):=Fin.ext (e.symm.trans at4)
  subst m
  let N:=edgeMatrix A g
  have north (k : Fin 9) (h : k≠4):=rest k h
  have c1 : fw N 1 (1:Fin s→K) (F.spine.node 1)≠0:=
    D.col_step (north 0 (by decide)) (north 1 (by decide)) (D.all_col 1) (by exact one_ne_zero) (F.spine.edge 0)
  have c2:=D.col_step (north 1 (by decide)) (north 2 (by decide))
    (D.col_power (D.all_col 1) 1) c1 (F.spine.edge 1)
  change fw N 1 (fw N 1 1) (F.spine.node 2)≠0 at c2
  rw [fw_fw] at c2
  have c3:=D.col_step (north 2 (by decide)) (north 3 (by decide))
    (D.col_power (D.all_col 1) 2) c2 (F.spine.edge 2)
  change fw N 1 (fw N 2 1) (F.spine.node 3)≠0 at c3
  rw [fw_fw] at c3
  have r1 : bw N 1 b (F.spine.node 7)≠0:=
    D.row_step (north 7 (by decide)) (north 8 (by decide)) D.true_row F.spine.terminal (F.spine.edge 7)
  have r2:=D.row_step (north 6 (by decide)) (north 7 (by decide))
    (D.row_power (c:=7) (n:=1) D.true_row) r1 (F.spine.edge 6)
  change bw N 1 (bw N 1 b) (F.spine.node 6)≠0 at r2
  rw [bw_bw] at r2
  have r3:=D.row_step (north 5 (by decide)) (north 6 (by decide))
    (D.row_power (c:=6) (n:=2) D.true_row) r2 (F.spine.edge 5)
  change bw N 1 (bw N 2 b) (F.spine.node 5)≠0 at r3
  rw [bw_bw] at r3
  exact ⟨c3,r3⟩

/-- Nonvanishing of the actual eight-hop mass is equivalent to
noncancellation through the middle doubleton, not to existence of an
individual eight-hop path. This is a path identity, not order nine. -/
theorem true_mass_iff (F : Frame A b g) (D : Profile (edgeMatrix A g) b 8) (at4 : D.level F.extra=4) :
    b ⬝ᵥ fw (edgeMatrix A g) 8 1≠0 ↔ middleEntry F≠0 := by
  obtain ⟨m,e,_,rest⟩:=F.fibres D
  have eq : m=(4:Fin 9):=Fin.ext (e.symm.trans at4)
  subst m
  obtain ⟨pr,su⟩:=outer_live F D at4
  rw [D.central_long_full (rest 3 (by decide)) (rest 5 (by decide))]
  exact ⟨fun nz e=>nz (by change ((edgeMatrix A g)^2) (F.spine.node 5) (F.spine.node 3)=0 at e;rw [e,zero_mul,mul_zero]),
    fun n=>mul_ne_zero su (mul_ne_zero n pr)⟩

end RKResearch.Certified.Graded.DepthEight.CentralPower
