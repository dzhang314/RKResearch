module

public import RKCert.ReviewedNative.Chronological.AnchoredSupportedPairSamples
public import RKCert.ReviewedNative.Chronological.AnchoredSupportedShortZeroFiber
public import RKCert.ReviewedNative.Chronological.AnchoredChainEndpoints
public import RKCert.ReviewedNative.Chronological.RationalSampledTransfer
import Lean.Elab.Tactic.Omega

public section

/-! # Genuine individual paid pairs in the first-deficient bank -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Polynomial Reverse

set_option maxHeartbeats 2500000

/-- The actual full terminal block supplies a supported primitive
preimage of any joint-kernel target. The paid predecessor
therefore has zero detecting head, and the target is zero. -/
theorem ResidualBand.first_deficient_finite_no_predecessor
    {K : Type*} [Field K] {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (near : 2*g*g+5*g≤d+1) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ annih P.W)
    let b := g*g+3*g
    let c := g*g+5*g
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    rowIngress T₀ 0 (e (g-1)+1) (e g)<g →
    ∀ (μ : K), μ≠0 → ∀ u z : I → K, z∈D.ker ⊓ T.ker → T u=μ • D u → T u=W.mkQ z →
      z=0 ∧ ∀ i : I, i.val.val<b → u i=0 := by
  classical
  intro T₀ C₀ e b c I W D T short μ μ₀ u z hz pr step
  have b₀ : 0<b := by dsimp only [b]; omega
  have bc : b≤c := by dsimp only [b,c]; omega
  let J := PhysicalInterval (d+1) b c
  let x (i : I) := P.x i.val
  let y (j : J) := P.x j.val
  let M := P.primitiveMatrix
  let B : Matrix J J K := M.submatrix Subtype.val Subtype.val
  let f := physicalIntervalInclusion (n := d+1) (c := c) b₀
  let E := extendColumn (K := K) f
  have ker := (P.first_deficient_prefix_kernel tri origin top large near short).1
  change D.ker=B.mulVecLin.ker.map E at ker
  have vis := P.first_deficient_terminal_errors_visible tri origin top large near short
  have jump := (P.first_deficient_prefix_pencil tri origin top large near short).2.1
  have stable := P.first_deficient_prefix_clock_stable tri origin top large near short
  have clockZ : x*z=0 := Submodule.disjoint_def.mp jump _ (stable z hz.1)
    ((Submodule.Quotient.mk_eq_zero W).mp (LinearMap.mem_ker.mp hz.2))
  have extInj : Function.Injective E := by
    intro v w eq
    funext j
    have e := congrFun eq (f j)
    change Function.extend f v 0 (f j)=Function.extend f w 0 (f j) at e
    simpa only [f.injective.extend_apply] using e
  have vanish (v : J → K) : E v ∘ physicalPrefixInclusion bc=0 := by
    funext i
    change Function.extend f v 0 (physicalPrefixInclusion bc i)=0
    apply Function.extend_apply' _ _ _
    rintro ⟨j,eq⟩
    have zz := congrArg (fun i : I => i.val.val) eq
    exact (Nat.not_lt.mpr j.property.1) (zz.symm ▸ i.property.2)
  obtain ⟨v,hv,ev⟩ := (Submodule.mem_map.mp (ker ▸ hz.1))
  have vClock : y*v=0 := by
    apply extInj
    rw [show E (y*v)=x*E v from (diagonalClock_extendColumn f x v).symm,ev,clockZ,map_zero]
  obtain ⟨full,_,comm⟩ := P.first_deficient_columns tri origin top large near short
  obtain ⟨w,_,bw⟩ := full_block_zero_fiber_preimage B y full comm v hv vClock
  have image : D (E w)=W.mkQ z := by
    change W.mkQ ((M.submatrix (Subtype.val : I → Fin (d+1)) Subtype.val).mulVecLin (E w))=W.mkQ z
    rw [show _=E (B.mulVecLin w) from physicalInterval_mulVecLin_extend M tri bc b₀ w,bw,ev]
  have early (w : I → K) (hw : w∈D.ker) : w ∘ physicalPrefixInclusion bc=0 := by
    obtain ⟨v,_,rfl⟩ := Submodule.mem_map.mp (ker ▸ hw)
    exact vanish v
  have head := physicalPrefix_predecessor_head_of_primitive_preimage M tri P.x P.W bc
    (le_rfl : c≤c) early μ μ₀ u z (E w) (vanish w) image pr step
  have uHead : u ∘ physicalPrefixInclusion bc=0 := head
  have zHead := early z hz.1
  have mem : x*u-z∈W := by
    apply (Submodule.Quotient.mk_eq_zero W).mp
    change W.mkQ (x*u-z)=0
    rw [map_sub,show W.mkQ (x*u)=T u from rfl,step,sub_self]
  have hid : x*u-z∈(physicalPrefixRestriction bc).ker := by
    apply LinearMap.mem_ker.mpr
    funext i
    change x (physicalPrefixInclusion bc i)*u (physicalPrefixInclusion bc i)-z (physicalPrefixInclusion bc i)=0
    rw [show u (physicalPrefixInclusion bc i)=0 from congrFun uHead i,
      show z (physicalPrefixInclusion bc i)=0 from congrFun zHead i,mul_zero,sub_self]
  have same : x*u=z := sub_eq_zero.mp (Submodule.disjoint_def.mp vis _ mem hid)
  refine ⟨?_,fun k hk => congrFun uHead ⟨k.val,k.property.1,hk⟩⟩
  funext k
  have nz := congrFun clockZ k
  change x k*z k=0 at nz
  by_cases zero : x k=0
  · change z k=0
    rw [← same,Pi.mul_apply,zero,zero_mul]
  · exact (mul_eq_zero.mp nz).resolve_left zero

/-- All fifteen honest starts in the grade-eighteen first-deficient
bank are singular. A one-shift start uses its actual paid
predecessor, and a two-shift start uses the existing three-state
sample. The ordinary zero and mixed infinity charges already force
a genuine rational whole-chain kernel in either case. -/
theorem ResidualBand.anchored_third_gain_first_deficient_rational_kernel
    {K κ η : Type*} [Field K] [Fintype κ] [Fintype η] [DecidableEq κ] [DecidableEq η]
    (P : ResidualBand K 17 2) (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤17 → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (G : (PhysicalPrefix 18 14 → K) →ₗ[K] (η → K)) (ontoG : Function.Surjective G)
    (L : ((PhysicalPrefix 18 14 → K) ⧸ prefixErrors P.W 14) ≃ₗ[K] (κ → K)) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ annih P.W)
    let c := 14
    let I := PhysicalPrefix 18 c
    let W := prefixErrors P.W c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H : Submodule K (I → K) := D.ker ⊓ T.ker
    let h := finrank K H
    let t := 2-h
    rowIngress T₀ 0 (e 1+1) (e 2)<2 →
    IsCompl G.ker H →
    let A := shiftedChainPencil (t := t) (L.toLinearMap.comp W.mkQ)
      (L.toLinearMap.comp T) (L.toLinearMap.comp D) G
    1≤finrank (RatFunc K) (A.map (algebraMap K[X] (RatFunc K))).mulVecLin.ker := by
  classical
  intro T₀ C₀ e c I W D T H h t short split A
  let Q' := L.toLinearMap.comp W.mkQ
  let T' := L.toLinearMap.comp T
  let D' := L.toLinearMap.comp D
  have ne : 2*2*2+5*2≤17+1 := by decide
  obtain ⟨half,z,l⟩ :=
    P.first_deficient_guarded_endpoint_nullities (t := t) anchor origin units top tri
      (by decide) ne G L.toLinearMap short split
  change 2*h≤2 at half
  have ht : t+h=2 := Nat.sub_add_cancel (by omega)
  obtain ⟨see,hidden⟩ := P.first_deficient_sample_geometry origin top tri (by decide) ne short
  have hh (z : I → K) (hz : z∈H) :
      z ∘ physicalPrefixInclusion (by decide : 10≤14)=0 := funext fun i => hidden z hz _ i.property.2
  let C := Finset.Icc 2 16
  let cast (i : ℕ) : K := if t=1 then ((i+1:ℕ):K) else (i:K)
  let S := C.image cast
  have paid (i : ℕ) (hi : i∈C) : 2 ≤ i ∧ i≤16 := Finset.mem_Icc.mp hi
  have off : 0∉S := by
    rintro hz
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp hz
    have h := paid _ hi
    by_cases one : t=1
    · exact units (i+1) (by omega) (by omega) (by simpa only [cast,one,ite_true] using eq)
    · exact units i (by omega) (by omega) (by simpa only [cast,one,ite_false] using eq)
  have inj : Set.InjOn cast (C : Set ℕ) := by
    intro i hi j hj eq
    have hx := paid _ hi
    have hy := paid _ hj
    have e : (i:K)=(j:K) := by
      by_cases one : t=1
      · exact add_right_cancel (by simpa only [cast,one,ite_true,Nat.cast_add,Nat.cast_one] using eq :
          (i:K)+1=(j:K)+1)
      · simpa only [cast,one,ite_false] using eq
    have conflict (a b : ℕ) (lt : a<b) (le : b≤16) (same : (a:K)=(b:K)) : False := by
      apply units (b-a) (by omega) (by omega)
      rw [Nat.cast_sub lt.le,same,sub_self]
    exact le_antisymm (le_of_not_gt fun n => conflict j i n hx.2 e.symm)
      (le_of_not_gt fun n => conflict i j n hy.2 e)
  have count : S.card=15 := (Finset.card_image_of_injOn inj).trans (by decide)
  have dimD := (P.first_deficient_prefix_kernel tri origin top (by decide) ne short).2
  have ontoD := (P.first_deficient_prefix_pencil tri origin top (by decide) ne short).1
  have cardI : Fintype.card I=13 := physical_block_card (by decide : 0<14) (by decide : 14≤18)
  have cardQ : Fintype.card κ=11 := by
    change finrank K D.ker=2 at dimD
    change Function.Surjective D at ontoD
    have size := D.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr ontoD,finrank_top,dimD,L.finrank_eq,finrank_fintype_fun_eq_card,
      finrank_fintype_fun_eq_card] at size
    change Fintype.card κ+2=Fintype.card I at size
    omega
  have cardG : Fintype.card η=h := by
    have size := G.ker.finrank_sup_add_finrank_inf_eq H
    rw [split.sup_eq_top,split.inf_eq_bot,finrank_top,finrank_bot,add_zero] at size
    have rankG := G.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr ontoG,finrank_top,finrank_fintype_fun_eq_card] at rankG
    change _ = _+h at size
    omega
  have budget : Fintype.card (Fin (t+1) × I) < S.card+t+t+(t*Fintype.card κ+Fintype.card η) := by
    rw [Fintype.card_prod,Fintype.card_fin,cardI,count,cardQ,cardG]
    omega
  have sample (a : K) (ha : a∈S) : 1≤finrank K (A.map (evalRingHom a)).mulVecLin.ker := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    have ri := paid _ hi
    let s := i-1
    have sa : s+1=i := by dsimp only [s]; omega
    have sp : 0<s := by dsimp only [s]; omega
    have sb : s+2≤17 := by dsimp only [s]; omega
    change 1≤finrank K ((shiftedChainPencil (t := t) Q' T' D' G).map (evalRingHom (cast i))).mulVecLin.ker
    by_cases one : t=1
    · have read : cast i=((s+2:ℕ):K) := by rw [show s+2=i+1 by omega]; exact ite_eq_left one
      rw [one,read]
      have pred (u z : I → K) (hz : z∈H) (pr : T u=((s+1:ℕ):K) • D u) (st : T u=W.mkQ z) :
          u ∘ physicalPrefixInclusion (by decide : 10≤14)=0 := by
        obtain ⟨_,head⟩ := P.first_deficient_finite_no_predecessor origin top tri
          (by decide) ne short ((s+1:ℕ):K) (units _ (by omega) (by omega)) u z hz pr st
        exact funext fun k => head _ k.property.2
      exact P.actual_pair_sample_nullity_of_predecessor anchor origin units top tri
        (by decide : 10≤14) see hh pred G L.toLinearMap sp sb split.sup_eq_top
    · have two : t=2 := by omega
      have read : cast i=((s+1:ℕ):K) := by rw [sa]; exact ite_eq_right one
      rw [two,read]
      exact P.actual_chain_sample_nullity anchor origin units top tri
        (by decide : 10≤14) see G L.toLinearMap sp (by decide : 2≤2) sb split.sup_eq_top hidden
  exact shiftedChainPencil_rational_kernel_of_paid_samples Q' T' D' G
    (L.surjective.comp W.mkQ_surjective) ontoG S off budget sample z l

end RKResearch.Certified.Graded.Chronological
