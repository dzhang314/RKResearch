module

public import ERK12WidthEighteenEigenLiteralPairs
public import ERKLiteralPhysicalSuffix

@[expose] public section

/-! # Two retained endpoint stages determine the reduced reverse rows -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse FiniteRootedTree Module
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K]

abbrev eigenRetainedLast : Fin 17 := Fin.last 16
abbrev eigenRetainedSecond : Fin 17 := (Fin.last 15).castSucc
abbrev eigenRetainedThird : Fin 17 := (Fin.last 14).castSucc.castSucc

abbrev eigenRetainedRatio (B : Matrix (Fin 17) (Fin 17) K) : K :=
  reflectedClock B eigenRetainedSecond/reflectedClock B eigenRetainedLast

/-- The last two genuine retained sites determine the affine
interpolation of both paid rank-two rows, with no division by a
discrepancy at any earlier position. -/
structure EigenLiteralTailData (B : Matrix (Fin 17) (Fin 17) K) (w : Fin 17→K) : Prop where
  lastLive : w eigenRetainedLast≠0
  secondLive : w eigenRetainedSecond≠0
  lastClock : reflectedClock B eigenRetainedLast≠0
  ratioZero : eigenRetainedRatio B≠0
  ratioOne : eigenRetainedRatio B≠1
  ratioTwo : eigenRetainedRatio B≠2
  lastSeed : firstSeed B w eigenRetainedLast=
    -(w eigenRetainedLast*reflectedClock B eigenRetainedLast)
  secondSeed : firstSeed B w eigenRetainedSecond=
    w eigenRetainedSecond*reflectedClock B eigenRetainedLast*eigenRetainedRatio B*(eigenRetainedRatio B-2)
  reflectedOne : reflectedStageRow B w 1=reflectedClock B eigenRetainedLast • firstSeed B w
  advance (i : Fin 17) : (eigenRetainedRatio B-2)*mat B.transpose (firstSeed B w) i=
    -(reflectedClock B i-reflectedClock B eigenRetainedLast)*firstSeed B w i
  reflectedTwo (i : Fin 17) : (eigenRetainedRatio B-2)*reflectedStageRow B w 2 i=
    reflectedClock B eigenRetainedLast*
      ((eigenRetainedRatio B-2)*reflectedClock B eigenRetainedLast-
        (eigenRetainedRatio B-1)*(reflectedClock B i-reflectedClock B eigenRetainedLast))*firstSeed B w i

private theorem two_reverse_rows_are_affine (d y v : Fin 17→K)
    (pay : v∈K∙d ⊔ K∙diag y d) :
    ∃ a r : K, ∀ k, v k=(a+r*y k)*d k := by
  obtain ⟨_,hs,_,ht,h⟩ := Submodule.mem_sup.mp pay
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hs
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp ht
  refine ⟨a,r,fun k=>?_⟩
  have e := congrFun h k
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,diag_apply] at e
  linear_combination -e

variable [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- If no same-width alignment exists, the last two retained
physical stages of the actual eigenrow fold are live, off-unit,
and distinct. Their genuine paid rows determine the displayed
rank-two formulas on all retained positions. -/
theorem actual_eigen_literal_tail_data
    (floor : OrdinaryElevenNoWidthSixteen K)
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (no : ¬AlignedOrdinaryTwelveWidthEighteen K)
    {x : Fin 17} (frame : EigenLiteralFrame A b x)
    (escape : ¬(annih (treeSpace A 9)).map (diag (nodes A))≤annih (treeSpace A 9)) :
    EigenLiteralTailData (prefixMatrix A (Nat.le_succ 17)) (literalTerminalFold x b) := by
  let B := prefixMatrix A (Nat.le_succ 17)
  let w := literalTerminalFold x b
  let d := firstSeed B w
  let η := literalTerminalDiscrepancy A x
  let Y := reflectedClock B
  let j := eigenRetainedLast
  let p := eigenRetainedSecond
  let y := Y j
  let z := Y p
  let l := eigenRetainedRatio B
  let T := B j p*w j
  let M := mat B.transpose d
  let R := reflectedStageRow B w 2
  have st := prefix_strict_lower strict (Nat.le_succ 17)
  have nonalign : firstSeed A b≠0 := fun h=>no ⟨A,b,strict,ho,h⟩
  have oldOff := (actual_width_eighteen_nonalignable_terminal_contacts strict ho no).1
  obtain ⟨pay,wj,yn,_,_⟩ := actual_eigen_literal_first_and_last strict ho frame
  change w j≠0 at wj
  change y≠0 at yn
  obtain ⟨shape9,shape8,ker⟩ := actual_eigen_literal_reverse_shape strict ho f6 nonalign frame escape
  have dj : d j= -(w j*y) := by
    change firstSeed B w j=_
    rw [first_seed_at,strict_transpose_at_last st,zero_sub]
  have djn : d j≠0 := by rw [dj]; exact neg_ne_zero.mpr (mul_ne_zero wj yn)
  have r1j : reflectedStageRow B w 1 j= -(w j*y^2) := by
    rw [reflected_row_at,strict_transpose_at_last st]
    ring
  have ref1 : reflectedStageRow B w 1=y • d := by
    have e : reflectedStageRow B w 1∈annih (treeSpace B 9) :=
      actual_eigen_literal_reflected_annih strict ho frame (g:=9) (k:=1) (by decide) (by decide)
    rw [shape9] at e
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp e
    have atJ := congrFun ha j
    change a*d j=reflectedStageRow B w 1 j at atJ
    rw [r1j] at atJ
    have aEq : a=y := mul_right_cancel₀ djn (atJ.trans (by rw [dj]; ring))
    simpa only [aEq] using ha.symm
  have a0 : d p=T-w p*z := by
    change firstSeed B w p=_
    rw [first_seed_at,strict_transpose_at_second_last (n:=15) st]
  have a1 : 2*y*T-w p*z^2=y*d p := by
    have e := congrFun ref1 p
    rw [reflected_row_at,strict_transpose_at_second_last (n:=15) st] at e
    change ((1+1:ℕ):K)*(B j p*(w j*y^1))-w p*z^(1+1)=y*d p at e
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat,pow_one] at e
    dsimp only [T]
    linear_combination e
  have rel : y*T=w p*z*(z-y) := by linear_combination a1+y*a0
  have zy : z=l*y := (div_mul_cancel₀ z yn).symm
  have ht : T=w p*y*l*(l-1) := by
    apply mul_left_cancel₀ yn
    rw [rel,zy]
    ring
  have dp : d p=w p*y*l*(l-2) := by
    rw [a0,ht,zy]
    ring
  have gone (tap : B j p=0) (k : Fin 17) : B k p=0 := by
    by_cases e : k=j
    · exact e.symm ▸ tap
    · have old : k.val≠16 := fun v=>e (Fin.ext v)
      apply st
      change k.val≤15
      have := k.isLt
      omega
  have wp : w p≠0 := by
    intro e
    have zero : T=0 := by rw [ht,e,zero_mul,zero_mul,zero_mul]
    have tap : B j p=0 := (mul_eq_zero.mp zero).resolve_right wj
    obtain ⟨D,v,st',ord'⟩ := strict_crop_one_unused_zero_weight (n:=16)
      st frame.orderEleven p (gone tap) e
    exact floor D v st' ord'
  have zn : z≠0 := by
    intro e
    have lz : l=0 := by change z/y=0; rw [e,zero_div]
    have tz : T=0 := by rw [ht,lz,mul_zero,zero_mul]
    have dz : d p=0 := by rw [a0,tz,e,mul_zero,sub_self]
    have tap : B j p=0 := (mul_eq_zero.mp tz).resolve_right wj
    have atP := congrFun pay p
    change d p= -b (Fin.last 17)*η p at atP
    have ηz : η p=0 := (mul_eq_zero.mp (atP.symm.trans dz)).resolve_left
      (neg_ne_zero.mpr (actual_width_eighteen_last_physical_weight_ne_zero strict ho))
    exact no (literal_fold_unused_unit_aligns strict ho (by decide) frame.sameClock oldOff
      p wp e (gone tap) ηz)
  have l0 : l≠0 := div_ne_zero zn yn
  have l1 : l≠1 := by
    intro e
    have same : z=y := by rw [zy,e,one_mul]
    exact actual_eigen_literal_live_tail_clock_ne strict ho f6 nonalign frame escape
      (i:=p) (j:=j) (by decide) (by decide) (by decide) wp wj zn same
  have m8 : M∈annih (treeSpace B 8) := by
    apply mem_annih.mpr
    intro v hv
    rw [show M=mat B.transpose d from rfl,row_mat_transpose]
    exact (ker _).mpr (mat_treeSpace B 8 hv)
  have r8 : R∈annih (treeSpace B 8) :=
    actual_eigen_literal_reflected_annih strict ho frame (g:=8) (k:=2) (by decide) (by decide)
  rw [shape8] at m8 r8
  obtain ⟨a,q,m⟩ := two_reverse_rows_are_affine d Y M m8
  obtain ⟨u,v,r⟩ := two_reverse_rows_are_affine d Y R r8
  have mj : M j=0 := strict_transpose_at_last st d
  have mp : M p= -y*T := by
    change mat B.transpose d p=_
    rw [strict_transpose_at_second_last (n:=15) st,dj]
    dsimp only [T]
    ring
  have l2 : l≠2 := by
    intro e
    have pd : d p=0 := by rw [dp,e,sub_self,mul_zero]
    have zero : M p=0 := by rw [m p,pd,mul_zero]
    rw [mp,ht,e] at zero
    have nz : -y*(w p*y*(2:K)*(2-1))≠0 :=
      mul_ne_zero (neg_ne_zero.mpr yn)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero wp yn) (by norm_num)) (by norm_num))
    exact nz zero
  have dpn : d p≠0 := by
    rw [dp]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero wp yn) l0) (sub_ne_zero.mpr l2)
  have aq : a+q*y=0 := (mul_eq_zero.mp ((m j).symm.trans mj)).resolve_right djn
  have ap : (l-2)*(a+q*z)= -y*(l-1) := by
    apply mul_right_cancel₀ dpn
    rw [mul_assoc,←m p,mp,ht,dp]
    ring
  have mq : (l-2)*q= -1 := by
    apply mul_right_cancel₀ (mul_ne_zero yn (sub_ne_zero.mpr l1))
    rw [zy] at ap
    linear_combination ap-(l-2)*aq
  have Madv (i : Fin 17) : (l-2)*M i= -(Y i-y)*d i := by
    rw [m i]
    linear_combination (l-2)*d i*aq+(Y i-y)*d i*mq
  have rj : R j=y^2*d j := by
    change reflectedStageRow B w 2 j=_
    rw [reflected_row_at,strict_transpose_at_last st,dj]
    ring
  have rp : R p=3*y^2*T-w p*z^3 := by
    change reflectedStageRow B w 2 p=_
    rw [reflected_row_at,strict_transpose_at_second_last (n:=15) st]
    change ((2+1:ℕ):K)*(B j p*(w j*y^2))-w p*z^(2+1)=_
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat]
    dsimp only [T]
    ring
  have uv : u+v*y=y^2 := mul_right_cancel₀ djn ((r j).symm.trans rj)
  have up : (l-2)*(u+v*z)=y^2*(-l^2+3*l-3) := by
    apply mul_right_cancel₀ dpn
    rw [mul_assoc,←r p,rp,ht,dp,zy]
    ring
  have rv : (l-2)*v= -y*(l-1) := by
    apply mul_right_cancel₀ (mul_ne_zero yn (sub_ne_zero.mpr l1))
    rw [zy] at up
    linear_combination up-(l-2)*uv
  have part (i : Fin 17) : (l-2)*R i=y*((l-2)*y-(l-1)*(Y i-y))*d i := by
    rw [r i]
    linear_combination (l-2)*d i*uv+(Y i-y)*d i*rv
  exact ⟨wj,wp,yn,l0,l1,l2,dj,dp,ref1,Madv,part⟩

#print axioms actual_eigen_literal_tail_data

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
