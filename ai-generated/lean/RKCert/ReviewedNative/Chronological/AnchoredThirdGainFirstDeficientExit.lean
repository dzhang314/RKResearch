module

public import RKCert.ReviewedNative.Chronological.AnchoredThirdGainFirstDeficientTransfer
public import RKCert.ReviewedNative.Chronological.AnchoredPolynomialProfile
public import RKCert.ReviewedNative.Chronological.AnchoredTerminalBlockGrowth
public import RKCert.ReviewedNative.Chronological.AnchoredThirdGainScalarExit
import RKCert.ReviewedNative.Chronological.RationalPrimitiveColumnProfile
import RKCert.ReviewedNative.Chronological.RationalScalarClockDenominator
import RKCert.ReviewedNative.Chronological.RationalTransferReflection
import Mathlib.LinearAlgebra.Matrix.Rank
import Lean.Elab.Tactic.Omega

public section

/-! # The exact grade-eighteen first-deficient exit -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial Reverse

set_option maxHeartbeats 3900000

/-- The actual first-deficient allocation at grade eighteen has
the same normalized terminal basis, the preceding shortened
profile, and the exact affine scalar shift. The shared seventeen-
input contradiction uses only genuine finite predecessors. -/
theorem ResidualBand.anchored_third_gain_first_deficient_no_bank
    {K : Type*} [Field K] (P : ResidualBand K 17 2)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤34 → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ annih P.W)
    rowIngress T₀ 0 (e 1+1) (e 2)<2 → False := by
  classical
  intro T₀ C₀ e₀ short
  let ne : 2*2*2+5*2≤17+1 := by decide
  let hc : 10≤14 := by decide
  let I := PhysicalPrefix 18 14
  let J := PhysicalPrefix 18 10
  let W := prefixErrors P.W 14
  let D := prefixPrimitive P.primitiveMatrix P.W 14
  let T := prefixClock P.x P.W 14
  let H : Submodule K (I → K) := D.ker ⊓ T.ker
  let h := finrank K H
  let t := 2-h
  let L := (Module.finBasis K ((I → K) ⧸ W)).equivFun
  let Q' := L.toLinearMap.comp W.mkQ
  let D' := L.toLinearMap.comp D
  let T' := L.toLinearMap.comp T
  let Q := Q'.toMatrix'
  let B := D'.toMatrix'
  let Tc := T'.toMatrix'
  let ρ := algebraMap K[X] (RatFunc K)
  let x (i : I) := P.x i.val
  let jH := physicalPrefixInclusion (n := 18) hc
  have u17 (k : ℕ) (k₀ : 0<k) (kd : k≤17) : (k:K)≠0 := units k k₀ (by omega)
  have endUnit : ((18:ℕ):K)≠0 := units 18 (by decide) (by decide)
  obtain ⟨W₀,hW₀⟩ := H.exists_isCompl
  let chart := (Module.finBasis K H).equivFun
  let G := chart.toLinearMap.comp (H.projectionOnto W₀ hW₀)
  have onto : Function.Surjective G := chart.surjective.comp (Submodule.projectionOnto_surjective hW₀)
  have kerG : G.ker=W₀ := by
    change (chart.toLinearMap.comp (H.projectionOnto W₀ hW₀)).ker=W₀
    rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr chart.injective),
      Submodule.ker_projectionOnto]
  have split : IsCompl G.ker H := kerG.symm ▸ hW₀.symm
  let A := shiftedChainPencil (t := t) Q' T' D' G
  have detect := P.first_deficient_terminal_errors_visible tri origin top (by decide) ne short
  obtain ⟨n,U,M,rows,pos,full,unit,_,pivot,regU,regM,pen,tr,⟨basis,rng,proj⟩,lower⟩ :=
    P.anchored_third_gain_first_deficient_regular_transfer anchor origin u17 top tri G onto L short split
  let βne : Nonempty (Fin n) := ⟨⟨0,pos⟩⟩
  obtain ⟨sh,primitive,cap⟩ := physicalPrefix_errors_and_proper_clock_cap P.primitiveMatrix tri
    P.x P.W hc detect L U M regU regM pen tr
  have grow := P.first_deficient_terminal_proper_degree_two tri origin top (by decide) ne L short
    U rows pivot regU cap pen
  obtain ⟨inj0,unit0,intertwine⟩ := proper_quadratic_leading_transfer x U M regM sh cap
    (fun a nz => by obtain ⟨i,_,proper,degree⟩ := grow a nz; exact ⟨i,proper,degree⟩)
  have law (i : {i : I // x i≠0}) (j : Fin n) :
      (properQuadraticLeading x U*regularTransferLeading M) i j=x i.val*properQuadraticLeading x U i j := by
    simpa only [Matrix.diagonal_mul] using congrArg (fun a : Matrix {i : I // x i≠0} (Fin n) K =>
      a i j) intertwine
  have jet := proper_quadratic_first_jet x U M regM sh cap
  obtain ⟨r,f,p,i,a₀,a₁,b₀,b₁,μ,ε,_,_,fnz,μ₀,outer,rp,ri,independent,scalar⟩ :=
    P.first_deficient_polynomial_profile_of_two (κ := Fin (finrank K ((I → K) ⧸ W))) (β := Fin n)
      origin top tri (by decide) ne u17 endUnit short L U M
      regU regM unit pen tr lower sh primitive cap inj0 unit0 law (fun i j => jet i j)
  obtain ⟨penr,cleared⟩ := rational_polynomial_outer_affine_profile Q Tc B U M r f μ ε fnz
    outer pen tr scalar
  have rankU : U.rank≤1 := by
    rw [outer]
    exact Matrix.rank_vecMulVec_le _ _
  rw [Matrix.rank,LinearMap.finrank_range_of_inj full,finrank_fintype_fun_eq_card,Fintype.card_fin] at rankU
  have hn : n=1 := Nat.le_antisymm rankU pos
  subst n
  obtain ⟨e,bezout⟩ := polynomial_profile_bezout_of_affine_pair r p i a₀ a₁ b₀ b₁ rp ri independent
  have f₀ : f 0≠0 := fun z => fnz (funext fun j => (congrArg f (Subsingleton.elim j 0)).trans z)
  have shape (i : I) : U i 0=ρ (r i)*f 0 :=
    congrArg (fun U : Matrix I (Fin 1) (RatFunc K) => U i 0) outer
  obtain ⟨j,v,_,maximal,shiftNZ,mem,line,final,shiftBezout⟩ :=
    rational_scalar_chain_final_polynomial_profile U basis (t:K) (fun i => (Fin.last t,i)) proj
      r e (f 0) f₀ shape bezout
  have shiftedRank : LinearMap.range basis.mulVecLin=(A.map ρ).mulVecLin.ker := rng
  rw [shiftedRank] at mem line
  let row₀ := jH (rows 0)
  have pivot₀ : U row₀ 0=1 := by
    have eq := congrArg (fun A : Matrix (Fin 1) (Fin 1) (RatFunc K) => A 0 0) pivot
    simpa only [row₀,jH,Matrix.submatrix_apply,Function.Embedding.trans_apply,id_eq,Matrix.one_apply_eq] using eq
  let u₀ : Fin 1 → K := fun _ => 1
  have uPos : u₀≠0 := fun z => one_ne_zero (congrFun z 0)
  obtain ⟨m,_,proper,high⟩ := grow u₀ uPos
  have peak : (U m 0).intDegree=2 := by
    change (∑ j, U m j*algebraMap K (RatFunc K) (u₀ j)).intDegree=2 at high
    simpa only [Fin.sum_univ_one,u₀,map_one,mul_one] using high
  have capAll (k : I) : (U k 0).intDegree≤2 := by
    by_cases xp : x k=0
    · exact ((mem_regularRationalRows _).mp (rational_zeroClock_rows_regular x U M regM unit0 sh k xp) 0).trans (by decide)
    · exact cap k xp 0
  obtain ⟨_,q₂,highest,head₀⟩ := rational_polynomial_profile_degree_gap
    r (fun k => U k 0) (f 0) f₀ (fun k => (shape k).trans (mul_comm _ _))
    row₀ m 2 (by decide) pivot₀ peak capAll
  have degEq : (r m).natDegree=(r j).natDegree := Nat.le_antisymm (maximal m) (highest j)
  have head (k : I) (kh : k.val.val<10) : (r k).natDegree+2≤(r j).natDegree :=
    (head₀ k (regU (⟨k.val,k.property.1,kh⟩ : J) 0)).trans_eq degEq
  have clock : Q*diagonal x=Tc := (physicalPrefix_reads_as_products P.primitiveMatrix P.x P.W L).2
  have qKer : Q.mulVecLin.ker=W := by
    rw [show Q.mulVecLin=Q' from LinearMap.ext fun v => LinearMap.toMatrix'_mulVec _ v,
      show Q'=L.toLinearMap.comp W.mkQ from rfl,
      LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr L.injective),Submodule.ker_mkQ]
  have sees (v : I → K) (hv : v∈Q.mulVecLin.ker) (z : ∀ k, v (jH k)=0) : v=0 := by
    have hvW : v∈W := qKer ▸ hv
    exact Submodule.disjoint_def.mp detect _ hvW (LinearMap.mem_ker.mpr (funext z))
  obtain ⟨_,parameter⟩ := rational_scalar_clock_of_cleared_affine_profile Q Tc B x clock jH sees r m q₂
    (fun k => (head _ k.property.2).trans_eq degEq.symm) μ ε μ₀ penr cleared
  have normalized : ρ (X+C ((r j).natDegree:K)) • rationalRead B (ρ ∘ r)=
      RatFunc.C μ • rationalRead Q (parameterShiftVec I (1:K) (ρ ∘ r)) := by
    rw [← degEq,← parameter]
    exact cleared
  have dimD : finrank K D.ker=2 :=
    (P.first_deficient_prefix_kernel tri origin top (by decide) ne short).2
  obtain ⟨_,half⟩ := P.first_deficient_pencil_endpoint anchor tri origin top
    (fun k => u17 _ (by omega) (by have := k.isLt; omega)) (by decide) ne short
  change 2*h≤2 at half
  have small : h≤1 := by omega
  have stable := P.first_deficient_prefix_clock_stable tri origin top (by decide) ne short
  obtain ⟨seen,hidden⟩ := P.first_deficient_sample_geometry origin top tri (by decide) ne short
  have previous := P.first_deficient_finite_no_predecessor origin top tri (by decide) ne short
  have shiftDeg : ((r j).comp (X+C (t:K))).natDegree=(r j).natDegree := by
    rw [natDegree_comp,natDegree_X_add_C,mul_one]
  exact P.anchored_third_gain_scalar_profile_no_bank anchor origin units top tri (by decide : 0<10)
    hc seen L dimD small stable hidden previous G onto split r e j v μ μ₀ (degEq ▸ q₂)
    maximal head bezout penr normalized shiftNZ shiftDeg shiftBezout (LinearMap.mem_ker.mp mem) line final

end RKResearch.Certified.Graded.Chronological
