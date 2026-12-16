module

public import RKCert.ReviewedNative.Chronological.AnchoredScalarCofactorExit
public import RKCert.ReviewedNative.Chronological.AnchoredFirstDeficientScalarExit
public import RKCert.ReviewedNative.Chronological.AnchoredSupportedStableTransfer
public import RKCert.ReviewedNative.Chronological.AnchoredScalarSampleAlignment
import Lean.Elab.Tactic.Omega

public section

/-! # The scalar exit at the exact grade-eighteen terminal cut -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial Reverse

set_option maxHeartbeats 3100000

/-- The three residual scalar configurations use the same
seventeen-input exit. The actual whole guarded chain must have
a primitive polynomial final profile of one rational dimension.
The single-shift branch uses an actual predecessor; the two-shift
branch pays the extra finite root at minus one. -/
theorem ResidualBand.anchored_third_gain_scalar_profile_no_bank
    {K κ : Type*} [Field K] [Fintype κ] [DecidableEq κ] (P : ResidualBand K 17 2)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤34 → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0) {head : ℕ} (h₀ : 0<head) (hc : head≤14)
    (visible : ∀ w∈P.W, (∀ i : Fin 18, i.val<head → w i=0) → w=0)
    (L : ((PhysicalPrefix 18 14 → K) ⧸ prefixErrors P.W 14) ≃ₗ[K] (κ → K)) :
    let I := PhysicalPrefix 18 14
    let W := prefixErrors P.W 14
    let D := prefixPrimitive P.primitiveMatrix P.W 14
    let T := prefixClock P.x P.W 14
    let H : Submodule K (I → K) := D.ker ⊓ T.ker
    let h := finrank K H
    let t := 2-h
    finrank K D.ker=2 → h≤1 →
    (∀ z∈D.ker, (fun i : I => P.x i.val)*z∈D.ker) →
    (∀ z∈H, ∀ i : I, i.val.val<head → z i=0) →
    (∀ (a : K), a≠0 → ∀ u z : I → K, z∈H → T u=a • D u → T u=W.mkQ z →
      z=0 ∧ ∀ i : I, i.val.val<head → u i=0) →
    ∀ G : (I → K) →ₗ[K] (Fin h → K), Function.Surjective G → IsCompl G.ker H →
    let Q' := L.toLinearMap.comp W.mkQ
    let D' := L.toLinearMap.comp D
    let T' := L.toLinearMap.comp T
    let A := shiftedChainPencil (t := t) Q' T' D' G
    let τ := algebraMap K[X] (RatFunc K)
    ∀ (r e : I → K[X]) (j : I) (v : Fin (t+1) × I → RatFunc K) (μ : K), μ≠0 →
      let q := (r j).natDegree
      let R (i : I) := (r i).comp (X+C (t:K))
      let S (i : I) := (e i).comp (X+C (t:K))
      let u := τ ∘ r
      2≤q → (∀ i, (r i).natDegree≤q) → (∀ i : I, i.val.val<head → (r i).natDegree+2≤q) →
      (∑ i, e i*r i)=1 → u∈rationalPencilKernel T'.toMatrix' D'.toMatrix' 0 →
      τ (X+C (q:K)) • rationalRead D'.toMatrix' u=
        RatFunc.C μ • rationalRead Q'.toMatrix' (parameterShiftVec I (1:K) u) →
      R j≠0 → (R j).natDegree=q → (∑ i, S i*R i)=1 →
      (A.map τ).mulVecLin v=0 → (∀ w∈(A.map τ).mulVecLin.ker, ∃ b : RatFunc K, w=b • v) →
      (∀ i, v (Fin.last t,i)=τ (R i)/τ (R j)) → False := by
  classical
  intro I W D T H h t dimD half stable hidden pred G onto split Q' D' T' A τ
    r e j v μ μ₀ q R S u q₂ deg gap bezout pen scalar rNZ rDeg rBez kV line final
  have shortUnits (k : ℕ) (k₀ : 0<k) (kd : k≤17) : (k:K)≠0 := units k k₀ (by omega)
  have ht : t+h=2 := Nat.sub_add_cancel (by omega)
  have tp : 0<t := by omega
  have t₂ : t≤2 := by omega
  have cd : Fintype.card I=13 := physical_block_card (by decide : 0<14) (by decide : 14≤18)
  obtain ⟨cardQ,_,infi⟩ := P.anchored_guarded_endpoint_charges_of_clock_subspace (loss := 0)
    anchor origin shortUnits top tri (by decide : 0<14) (by decide : 14≤18)
    G L dimD D.ker le_rfl stable (by rw [dimD,add_zero]) split
  have Lker : L.toLinearMap.ker=⊥ := LinearMap.ker_eq_bot.mpr L.injective
  have tKer : T'.ker=T.ker := LinearMap.ker_comp_of_ker_eq_bot _ Lker
  have dKer : D'.ker=D.ker := LinearMap.ker_comp_of_ker_eq_bot _ Lker
  have dimT : finrank K T.ker=2 := by
    have tOn : Function.Surjective T :=
      P.prefix_clock_onto anchor origin (fun i => shortUnits _ (by omega) (by omega)) 14
    have dOn : Function.Surjective D :=
      (P.anchored_prefix_primitive_duality origin top tri (by decide : 0<14) (by decide : 14≤18)).2.2
    have x := T.finrank_range_add_finrank_ker
    have y := D.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr tOn,finrank_top] at x
    rw [LinearMap.range_eq_top.mpr dOn,finrank_top,dimD] at y
    exact Nat.add_left_cancel (x.trans y.symm)
  have zero : t≤finrank K (T'.ker ⊓ G.ker : Submodule K (I → K)) := by
    let F := G.domRestrict T.ker
    have kerDim : finrank K F.ker=finrank K (T.ker ⊓ G.ker : Submodule K (I → K)) := by
      change finrank K (G.domRestrict T.ker).ker=_
      rw [LinearMap.ker_domRestrict,(T.ker.equivSubtypeMap (G.ker.comap T.ker.subtype)).finrank_eq,
        Submodule.map_comap_subtype,inf_comm]
    have bound := F.finrank_range_add_finrank_ker
    rw [kerDim,dimT] at bound
    have cap := Submodule.finrank_le F.range
    rw [finrank_fintype_fun_eq_card,Fintype.card_fin] at cap
    rw [tKer]
    omega
  let null (a : K) := finrank K (A.map (evalRingHom a)).mulVecLin.ker
  have basic (bad : Finset K) (off : 0∉bad) (extra : K[X])
      (rApart : ∀ a∈insert 0 bad, IsCoprime extra (X-C a))
      (rPaid : ∀ (w : Fin (t+1) × I → K[X]) (s : K[X]),
        (A.map τ).mulVecLin (τ ∘ w)=0 → (∀ i, w (Fin.last t,i)=s*R i) → extra∣s)
      (high : ∀ a∈bad, 2≤null a) :
      q+bad.card+t+(t-1)+h+1+extra.natDegree≤13+t*2 := by
    have budget := shiftedChainPencil_scalar_cofactor_cost_with_final_pivots
      Q' T' D' G (L.surjective.comp W.mkQ_surjective) onto cardQ tp zero
      (by simpa only [Nat.sub_zero] using infi) bad v R S j off high
      rNZ kV line final rBez extra (rApart 0 (Finset.mem_insert_self _ _))
      (fun a ha => rApart a (Finset.mem_insert_of_mem ha)) rPaid
    change (R j).natDegree+bad.card+t+(t-1)+Fintype.card (Fin h)+1+extra.natDegree ≤
      Fintype.card I+t*2 at budget
    simpa only [cd,Fintype.card_fin,rDeg] using budget
  have first := basic ∅ (Finset.notMem_empty _) 1 (fun _ _ => isCoprime_one_left)
    (fun _ _ _ _ => one_dvd _) (fun a ha => (Finset.notMem_empty a ha).elim)
  have qBefore : q≤13 := by
    rw [Finset.card_empty,natDegree_one] at first
    have tt : t*2=t+t := Nat.mul_two t
    omega
  have qCast : (q:K)≠0 := units q (by omega) (by omega)
  have charge (bad : Finset K) (off : 0∉bad) (offNeg : (-1:K)∉bad)
      (high : ∀ a∈bad, 2≤null a) : q+bad.card≤12 := by
    by_cases dead : h=0
    · have ts : t=2 := by omega
      have joint : D'.ker ⊓ T'.ker=(⊥ : Submodule K (I → K)) := by
        rw [dKer,tKer]
        exact Submodule.finrank_eq_zero.mp dead
      let E : K[X] := X-C (-1:K)
      have apart (a : K) (ha : a∈insert 0 bad) : IsCoprime E (X-C a) := by
        have neq : (-1:K)≠a := by
          intro eq
          rcases Finset.mem_insert.mp ha with az|ab
          · exact neg_ne_zero.mpr one_ne_zero (eq.trans az)
          · exact offNeg (by rw [eq]; exact ab)
        exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr neq).isUnit
      have source : X-C (1-(t:K))=E := by
        dsimp only [E]
        rw [ts]
        congr 2
        push_cast
        ring
      have stronger := basic bad off E apart (fun w s hw hl =>
        source ▸ scalar_polynomial_shift_last_factor Q' T' D' G r μ (q:K)
          qCast tp joint ⟨e,bezout⟩ pen scalar w s (LinearMap.mem_ker.mpr hw) hl) high
      rw [show E.natDegree=1 from natDegree_X_sub_C _,ts,dead] at stronger
      omega
    · have hh : h=1 := by omega
      have ts : t=1 := by omega
      have stronger := basic bad off 1 (fun _ _ => isCoprime_one_left) (fun _ _ _ _ => one_dvd _) high
      rw [natDegree_one,ts,hh] at stronger
      omega
  let starts := Finset.Icc 2 16
  let cast (i : ℕ) : K := if t=1 then ((i+1:ℕ):K) else (i:K)
  let Bad := starts.filter fun i => 2≤null (cast i)
  let good := starts\Bad
  let bad := Bad.image cast
  have inRange (i : ℕ) (hi : i∈starts) : 2 ≤ i ∧ i≤16 := Finset.mem_Icc.mp hi
  have badRange (i : ℕ) (hi : i∈Bad) : 2 ≤ i ∧ i≤16 := inRange _ (Finset.mem_filter.mp hi).1
  have high : ∀ a∈bad, 2≤null a := by
    rintro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp hi).2
  have not0 : 0∉bad := by
    intro ha
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp ha
    have hi := badRange _ hi
    by_cases h : t=1
    · exact units (i+1) (by omega) (by omega) (by simpa only [cast,h,ite_true] using eq)
    · exact units i (by omega) (by omega) (by simpa only [cast,h,ite_false] using eq)
  have notNeg : (-1:K)∉bad := by
    intro ha
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp ha
    have hi := badRange _ hi
    have zero := congrArg (fun x : K => x+1) eq
    rw [neg_add_cancel] at zero
    by_cases h : t=1
    · exact units (i+1+1) (by omega) (by omega)
        (by simpa only [cast,h,ite_true,Nat.cast_add,Nat.cast_one] using zero)
    · exact units (i+1) (by omega) (by omega)
        (by simpa only [cast,h,ite_false,Nat.cast_add,Nat.cast_one] using zero)
  have injCast : Set.InjOn cast (Bad : Set ℕ) := by
    intro a ha b hb eq
    have aRange := badRange _ ha
    have bRange := badRange _ hb
    have e : (a:K)=(b:K) := by
      by_cases h : t=1
      · exact add_right_cancel (by simpa only [cast,h,ite_true,Nat.cast_add,Nat.cast_one] using eq :
          (a:K)+1=(b:K)+1)
      · simpa only [cast,h,ite_false] using eq
    have contra (a b : ℕ) (ab : a<b) (bd : b≤16) (eq : (a:K)=(b:K)) : False := by
      apply units (b-a) (by omega) (by omega)
      rw [Nat.cast_sub ab.le,eq,sub_self]
    exact le_antisymm (le_of_not_gt fun h => contra b a h aRange.2 e.symm)
      (le_of_not_gt fun h => contra a b h bRange.2 e)
  have cap := charge bad not0 notNeg high
  have bCard : bad.card=Bad.card := Finset.card_image_of_injOn injCast
  have goodCard : good.card=15-Bad.card := by
    change (starts\Bad).card=_
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _),show starts.card=15 by decide]
  have enough : q+3≤good.card := by omega
  have Lsub : D'.ker ⊓ T'.ker=H := by rw [dKer,tKer]
  have cover : G.ker ⊔ (D'.ker ⊓ T'.ker)=⊤ := by rw [Lsub]; exact split.sup_eq_top
  have safe (k : ℕ) (kb : 2≤k) (ke : k≤17) : ((k+q:ℕ):K)≠0 := units _ (by omega) (by omega)
  refine P.retained_scalar_suffix_contradiction anchor origin shortUnits top tri h₀ hc
    (by decide : 14≤18) (by decide : 17≤17) visible r μ good μ₀ q₂ enough deg gap ?_
  intro F raw ev ratio i hi
  have hs := (Finset.mem_sdiff.mp hi).1
  have hr := inRange _ hs
  have small : ¬2≤null (cast i) := fun k => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hs,k⟩)
  refine ⟨hr.1,(by omega : i < 17),?_⟩
  by_cases one : t=1
  · have paid (k : Fin 1) : cast i+(k.val:K)≠0 ∧ cast i+(k.val:K)+(q:K)≠0 := by
      have e : k.val=0 := by have := k.isLt; omega
      simp only [cast,one,ite_true,e,Nat.cast_zero,add_zero,← Nat.cast_add]
      exact ⟨shortUnits (i+1) (by omega) (by omega),safe (i+1) (by omega) (by omega)⟩
    obtain ⟨st,_,_,_,nz,inside,_⟩ :=
      scalar_polynomial_guarded_sample Q' T' D' G r μ (q:K) (cast i)
        μ₀ (by decide : 0<1) paid ⟨e,bezout⟩ pen scalar cover
    have nz' : (fun j : Fin 2 × I => st j.1 j.2)≠0 :=
      fun z => nz (funext fun k => funext fun p => congrFun z (k,p))
    have low : 1≤null (cast i) := by
      apply Submodule.one_le_finrank_iff.mpr
      intro zero
      apply nz'
      have hn : (fun j : Fin 2 × I => st j.1 j.2)∈
          ((shiftedChainPencil (t := 1) Q' T' D' G).map (evalRingHom (cast i))).mulVecLin.ker := inside
      dsimp only [null,A] at zero
      rw [one] at zero
      rwa [zero,Submodule.mem_bot] at hn
    have simple : null (cast i)=1 := by omega
    have rank : finrank K ((shiftedChainPencil (t := 1) Q' T' D' G).map
        (evalRingHom (((i+1:ℕ):K)))).mulVecLin.ker=1 := by
      change finrank K ((shiftedChainPencil (t := t) Q' T' D' G).map
        (evalRingHom (cast i))).mulVecLin.ker=1 at simple
      have ci : cast i=((i+1:ℕ):K) := ite_eq_left one
      rwa [one,ci] at simple
    exact P.anchored_scalar_pair_predecessor_alignment anchor origin shortUnits top tri hc hr.1
      (by omega : i+1≤17) visible G L split (pred (i:K) (shortUnits i (by omega) (by omega)))
      r q μ μ₀ ⟨e,bezout⟩ pen scalar rank (safe i hr.1 (by omega)) (safe (i+1) (by omega) (by omega))
  · have two : t=2 := by omega
    let s := i-1
    have sa : ((s+1:ℕ):K)=cast i := by
      rw [show s+1=i by dsimp only [s]; omega]
      simp only [cast,one,ite_false]
    have sp : 0<s := by dsimp only [s]; omega
    have sb : s+2≤17 := by dsimp only [s]; omega
    have kcast (k : Fin 2) : cast i+(k.val:K)=((s+1+k.val:ℕ):K) := by
      simp only [← sa,Nat.cast_add]
    have paid (k : Fin 2) : cast i+(k.val:K)≠0 ∧ cast i+(k.val:K)+(q:K)≠0 := by
      have kb := k.isLt
      rw [kcast,← Nat.cast_add]
      exact ⟨shortUnits _ (by omega) (by omega),safe _ (by omega) (by omega)⟩
    have low := P.actual_chain_sample_nullity anchor origin shortUnits top tri hc visible
      G L.toLinearMap sp (by decide : 2≤2) sb split.sup_eq_top hidden
    have l : 1≤null (cast i) := by
      change 1≤finrank K ((shiftedChainPencil (t := t) Q' T' D' G).map
        (evalRingHom (cast i))).mulVecLin.ker
      rw [two,← sa]
      exact low
    have simple : null (cast i)=1 := by omega
    have rank : finrank K ((shiftedChainPencil (t := 2) Q' T' D' G).map
        (evalRingHom ((s+1:ℕ):K))).mulVecLin.ker=1 := by
      change finrank K ((shiftedChainPencil (t := t) Q' T' D' G).map
        (evalRingHom (cast i))).mulVecLin.ker=1 at simple
      rwa [two,← sa] at simple
    obtain ⟨w,wNZ,later,first,steps⟩ := P.anchored_scalar_sample_alignment
      anchor origin shortUnits top tri hc visible G L sp (by decide : 2≤2) sb split hidden
      r q μ μ₀ ⟨e,bezout⟩ pen scalar rank (fun k => sa.symm ▸ paid k)
    let u₀ : Fin 3 := 0
    let u₁ : Fin 3 := ⟨1,by decide⟩
    let u₂ : Fin 3 := ⟨2,by decide⟩
    have eq₀ := steps (0 : Fin 2)
    have eq₁ := steps (1 : Fin 2)
    have rat₀ : w u₁=ratio i*w u₀ := by
      change w u₁=(μ*(((s+1:ℕ):K)+((0:ℕ):K))/
        (((s+1:ℕ):K)+((0:ℕ):K)+(q:K)))*w u₀ at eq₀
      simpa only [ratio,Nat.cast_zero,add_zero,← Nat.cast_add,show s+1=i by dsimp only [s]; omega] using eq₀
    have rat₁ : w u₂=ratio (i+1)*w u₁ := by
      change w u₂=(μ*(((s+1:ℕ):K)+((1:ℕ):K))/
        (((s+1:ℕ):K)+((1:ℕ):K)+(q:K)))*w u₁ at eq₁
      simpa only [ratio,← Nat.cast_add,show s+1+1=i+1 by dsimp only [s]; omega] using eq₁
    have raw₁ := later u₁ (by decide)
    have raw₂ := later u₂ (by decide)
    have g₁ : s+u₁.val=i := by change s+1=i; dsimp only [s]; omega
    have g₂ : s+u₂.val=i+1 := by change s+2=i+1; dsimp only [s]; omega
    have cur : raw i=w u₁ • ev (i+1) := by
      simpa only [raw,ev,dite_eq_left (show i≤17 by omega),← Nat.cast_add,g₁,
        show s+1+u₁.val=i+1 by change s+1+1=i+1; dsimp only [s]; omega] using raw₁
    have nxt : raw (i+1)=w u₂ • ev (i+2) := by
      simpa only [raw,ev,dite_eq_left (show i+1≤17 by omega),← Nat.cast_add,g₂,
        show s+1+u₂.val=i+2 by change s+1+2=i+2; dsimp only [s]; omega] using raw₂
    have prev (k : F) (kh : k.val.val<head) : raw (i-1) k=w u₀*ev i k := by
      simpa only [raw,ev,u₀,Fin.val_zero,Nat.add_zero,dite_eq_left (show i-1≤17 by omega),
        show s+1=i by dsimp only [s]; omega,s] using first k kh
    exact ⟨w u₀,w u₁,w u₂,wNZ _,wNZ _,wNZ _,
      div_ne_zero (mul_ne_zero μ₀ (shortUnits i (by omega) (by omega))) (safe i (by omega) (by omega)),
      div_ne_zero (mul_ne_zero μ₀ (shortUnits (i+1) (by omega) (by omega))) (safe (i+1) (by omega) (by omega)),
      rat₀,rat₁,cur,nxt,prev⟩

end RKResearch.Certified.Graded.Chronological
