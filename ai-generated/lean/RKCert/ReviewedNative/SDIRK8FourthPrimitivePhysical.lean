module

public import RKCert.ReviewedNative.SDIRK8FourthPrimitivePath
public import RKCert.ReviewedNative.SDIRK8OriginalFourthDonorRows

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive
open CausalFour DelayedRatio Opening ShiftedWords CubicReads RearRead FrontRead GradedPathHeight
variable {K : Type*} [Field K] [CharZero K]

/-- Uncancelled equations for the actual input w, quadratic defect z, and
third strict action T at one site. No assertion that B(v) survives reduction. -/
structure Reads (g v h z w T : K) : Prop where
  defect : z*den v h=g^2*w*num v h
  path : 6*B v*(den v h*T)=6*B v*(g^3*(3*v-2)*w*nodal v h)

theorem path_of_reads {g v h z w T : K} (r : Reads g v h z w T) (hb : B v≠0) :
    den v h*T=g^3*(3*v-2)*w*nodal v h :=
  mul_left_cancel₀ (mul_ne_zero (by norm_num : (6:K)≠0) hb) r.path

theorem site {I : Type*} {M : (I→K)→ₗ[K](I→K)} {h w : I→K} {g t : K}
    (i : I) (o : Frame.OpeningLaws M h w g t) (ng : g≠0) (nt : t≠0)
    (eq : rawDefect M h w g i*fourthV g t (t/g) (h i)=w i*fourthU g t (t/g) (h i)) :
    Reads g (t/g) (h i/g) (rawDefect M h w g i) (w i) (M (M (M w)) i) := by
  let v:=t/g
  let H:=h i/g
  have tv : g*v=t:=by dsimp [v];field_simp
  have h₁ : g*H=h i:=by dsimp [H];field_simp
  let z:=rawDefect M h w g i
  let T:=M (M (M w)) i
  have row : z*den v H=g^2*w i*num v H:=by
    apply primitive_row g v H z (w i) ng (div_ne_zero nt ng)
    rw [tv,h₁];exact eq
  have tr : 6*B v*T=g*first v H*z+g^3*second v H*w i:=by
    apply primitive_trace g v H z (w i) T ng
    rw [tv,h₁];exact cubic_trace o i
  exact ⟨row,nodal_multiple g v H z (w i) T row tr⟩

variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem original_front (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) :
    let i:=F.spine.node 3;let M:=hop A g;let T:=M (M (M 1)) i
    Reads g (F.t/g) (shift A g i/g) (D2 A i) 1 T ∧ T≠0 := by
  let i:=F.spine.node 3
  let m:=hop A g
  let e:=F.ends o lo ng hd
  have d:=Frame.original_front_defect A g
  have r:=@site K _ _ _ m (shift A g) (1:Fin s→K) g F.t i (F.original_front_laws o lo ng hd e) ng e.live_front
  rw [show rawDefect m (shift A g) 1 g=D2 A from d] at r
  have h:=r (by simpa only [Pi.one_apply,one_mul] using Donor.original_front F o lo ng hd)
  refine ⟨h,?_⟩
  have p:=fourth_path F.frontChain.window (1:Fin s→K)
  exact p.trans_ne (mul_ne_zero (F.spine.edge 2)
    (mul_ne_zero (F.spine.edge 1) (mul_ne_zero (F.spine.edge 0) one_ne_zero)))

theorem original_rear (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) :
    let i:=F.spine.node 6;let M:=reverseStep A g;let T:=M (M (M b)) i
    Reads g (F.u/g) (rearShift A g i/g) (signedSecond A b i) (b i) T ∧ T≠0 := by
  let i:=F.spine.node 6
  let m:=reverseStep A g
  let e:=F.ends o lo ng hd
  have d:=Frame.original_rear_defect A b g (actual_first_signed o F.width.le lo g ng hd)
  have r:=@site K _ _ _ m (rearShift A g) b g F.u i (F.original_rear_laws o lo ng hd) ng e.live_rear
  rw [show rawDefect m (rearShift A g) b g=signedSecond A b from d] at r
  have h:=r (Donor.original_rear F o lo ng hd)
  refine ⟨h,?_⟩
  have p:=fourth_path F.rearChain.window b
  exact p.trans_ne (mul_ne_zero (F.spine.edge 6)
    (mul_ne_zero (F.spine.edge 7) (mul_ne_zero (F.spine.edge 8) F.spine.terminal)))

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive
