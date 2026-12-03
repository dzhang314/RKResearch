module

public import RKCert.ReviewedNative.SDIRK8AttainedDoubleMarkClock
public import RKCert.ReviewedNative.SDIRK8MarkedCellN
public import RKCert.ReviewedNative.SDIRK8MarkedCellNN
public import RKCert.ReviewedNative.SDIRK8MarkedCellNNN
public import RKCert.ReviewedNative.SDIRK8MarkedCellCN
public import RKCert.ReviewedNative.SDIRK8MarkedCellNC
public import RKCert.ReviewedNative.SDIRK8MarkedCellCNN
public import RKCert.ReviewedNative.SDIRK8MarkedCellNCN
public import RKCert.ReviewedNative.SDIRK8MarkedCellNNC
public import RKCert.ReviewedNative.SDIRK8MarkedCellCCN
public import RKCert.ReviewedNative.SDIRK8MarkedCellCNC
public import RKCert.ReviewedNative.SDIRK8MarkedCellNCC

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedCell
open GradedPathHeight ShiftedWords Accelerated CenteredRead

def gateWith {R : Type*} [CommRing R] (j : Placement) (f : Cell→R) := match j with
  | .early=>clearGate (f dataNN) (f dataNCN) (f dataNNC) (f dataNCC) (f dataNC) (f dataNC) (f dataN)
  | .central=>clearGate (f dataNN) (f dataCNN) (f dataNNC) (f dataCNC) (f dataNC) (f dataCN) (f dataN)
  | .late=>clearGate (f dataNN) (f dataCNN) (f dataNCN) (f dataCCN) (f dataCN) (f dataCN) (f dataN)

def marked {R : Type*} [CommRing R] (j : Placement) (g x y : R) := gateWith j (fun c=>value c g x y)

variable {K : Type*} [Field K] [CharZero K]
theorem normalized_gate (j : Placement) (g x y : K) :
    40320^3*(j.window g).gate g (g*x) (g*y)=(g^6)^3*marked j g x y := by
  cases j with
  | early=>
    change 40320^3*clearGate (trace g (g*x) (g*y) [.hop g,.hop g]) (trace g (g*x) (g*y) [.hop g,.mark 0,.hop g]) (trace g (g*x) (g*y) [.hop g,.hop g,.mark 0]) (trace g (g*x) (g*y) [.hop g,.mark 0,.mark 0]) (trace g (g*x) (g*y) [.hop g,.mark 0]) (trace g (g*x) (g*y) [.hop g,.mark 0]) (trace g (g*x) (g*y) [.hop g])=_
    rw [←scale_gate,cellNN,cellNCN,cellNNC,cellNCC,cellNC,cellN,scale_gate]
    rfl
  | central=>
    change 40320^3*clearGate (trace g (g*x) (g*y) [.hop g,.hop g]) (trace g (g*x) (g*y) [.mark 0,.hop g,.hop g]) (trace g (g*x) (g*y) [.hop g,.hop g,.mark 0]) (trace g (g*x) (g*y) [.mark 0,.hop g,.mark 0]) (trace g (g*x) (g*y) [.hop g,.mark 0]) (trace g (g*x) (g*y) [.mark 0,.hop g]) (trace g (g*x) (g*y) [.hop g])=_
    rw [←scale_gate,cellNN,cellCNN,cellNNC,cellCNC,cellNC,cellCN,cellN,scale_gate]
    rfl
  | late=>
    change 40320^3*clearGate (trace g (g*x) (g*y) [.hop g,.hop g]) (trace g (g*x) (g*y) [.mark 0,.hop g,.hop g]) (trace g (g*x) (g*y) [.hop g,.mark 0,.hop g]) (trace g (g*x) (g*y) [.mark 0,.mark 0,.hop g]) (trace g (g*x) (g*y) [.mark 0,.hop g]) (trace g (g*x) (g*y) [.mark 0,.hop g]) (trace g (g*x) (g*y) [.hop g])=_
    rw [←scale_gate,cellNN,cellCNN,cellNCN,cellCCN,cellCN,cellN,scale_gate]
    rfl

variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- Two true cleared polynomial equations on the same opening ratios.
The first and last placements do not require a nonzero shorter read. -/
theorem attained_polynomials (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (j : Placement)
    (l : F.incoming≤j.level.val) (r : j.level.val+F.outgoing≤8) :
    let x:=F.leftShift/g
    let y:=F.rightShift/g
    value dataNNN g x y=0 ∧ marked j g x y=0 := by
  have cap : 3≤j.level.val ∧ j.level.val≤5:=by cases j <;> decide
  have z:=F.every_middle o lo ng hd j.level cap.1 cap.2 l r
  have h:=z.zeros false false false (by simp [Permitted])
  change trace g F.leftShift F.rightShift [.hop g,.hop g,.hop g]=0 at h
  have q:=(actual_marks F j z).joint
  have v:=cellNNN g (F.leftShift/g) (F.rightShift/g)
  have p:=normalized_gate j g (F.leftShift/g) (F.rightShift/g)
  rw [mul_div_cancel₀ _ ng,mul_div_cancel₀ _ ng,h,mul_zero] at v
  rw [mul_div_cancel₀ _ ng,mul_div_cancel₀ _ ng,q,mul_zero] at p
  exact ⟨(mul_eq_zero.mp v.symm).resolve_left (pow_ne_zero 6 ng),
    (mul_eq_zero.mp p.symm).resolve_left (pow_ne_zero 3 (pow_ne_zero 6 ng))⟩

/-- All attained placements refer to the same original spine and the
same two opening ratios, not independently chosen polynomial roots. -/
theorem true_marked_elimination (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (g : K) (ng : g≠0) (hd : ∀i,A i i=g) (no : ∀i,¬Steps (edgeMatrix A g) b 9 i) :
    ∃ F : Frame A b g, ∀ j : Placement,F.incoming≤j.level.val → j.level.val+F.outgoing≤8 →
      Anchored F j ∧ value dataNNN g (F.leftShift/g) (F.rightShift/g)=0 ∧
        marked j g (F.leftShift/g) (F.rightShift/g)=0 := by
  obtain ⟨F⟩:=physical_frame o w lo g ng hd no
  exact ⟨F,fun j l r=>⟨attainable_marks F o lo ng hd j l r,attained_polynomials F o lo ng hd j l r⟩⟩

end RKResearch.Certified.Graded.DepthEight.MarkedCell
