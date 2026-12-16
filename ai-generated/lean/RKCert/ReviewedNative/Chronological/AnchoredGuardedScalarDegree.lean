module

public import RKCert.ReviewedNative.Chronological.AnchoredGuardedPolynomialProfile
public import RKCert.ReviewedNative.Chronological.PolynomialClockParameter
import RKCert.ReviewedNative.Chronological.RationalTransferReflection
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # The actual terminal degree gap and scalar denominator -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Polynomial Reverse

set_option maxHeartbeats 2700000

/-- The previous exact guarded polynomial profile attains its
maximum at a proper terminal row, two degrees above the head.
Its initialized scalar denominator is exactly `X+degree`.
The same profile still spans the entire guarded final projection. -/
theorem ResidualBand.first_deficient_guarded_scalar_degree
    {K κ η : Type*} [Field K] [Fintype κ] [Fintype η] [DecidableEq κ] [DecidableEq η] {d g : ℕ}
    (P : ResidualBand K d g) (anchor : P.x 0=0)
    (origin : ∀ w∈P.W, w 0=0) (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0)
    (endUnit : ((d+1:ℕ):K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0) (large : 3≤g) (near : 2*g*g+5*g≤d+1)
    (G : (PhysicalPrefix (d+1) (g*g+5*g) → K) →ₗ[K] (η → K))
    (ontoG : Function.Surjective G)
    (L : ((PhysicalPrefix (d+1) (g*g+5*g) → K) ⧸ prefixErrors P.W (g*g+5*g)) ≃ₗ[K] (κ → K)) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ annih P.W)
    let c := g*g+5*g
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H := D.ker ⊓ T.ker
    let t := g-finrank K H
    rowIngress T₀ 0 (e (g-1)+1) (e g)<g → IsCompl G.ker H →
    let Q' := L.toLinearMap.comp W.mkQ
    let D' := L.toLinearMap.comp D
    let T' := L.toLinearMap.comp T
    let A := shiftedChainPencil (t := t) Q' T' D' G
    let ρ := algebraMap K[X] (RatFunc K)
    let E := (A.map ρ).mulVecLin.ker
    let h := g*g+3*g
    ∃ (r : I → K[X]) (m : I) (μ : K),
      let q := (r m).natDegree
      let u := ρ ∘ r
      μ≠0 ∧ P.x m.val=μ ∧ h≤m.val.val ∧ 2≤q ∧
      (∀ k, (r k).natDegree≤q) ∧ (∀ k, k.val.val < h → (r k).natDegree+2≤q) ∧
      (∃ s : I → K[X], ∑ k, s k*r k=1) ∧
      u∈rationalPencilKernel T'.toMatrix' D'.toMatrix' 0 ∧
      ρ (X+C (q:K)) • rationalRead D'.toMatrix' u=
        RatFunc.C μ • rationalRead Q'.toMatrix' (parameterShiftVec I (1:K) u) ∧
      (∀ w∈E, ∃ s : RatFunc K, ∀ k, w (Fin.last t,k)=s*ρ ((r k).comp (X+C (t:K)))) ∧
      finrank (RatFunc K) E=1 ∧
      ∀ (bad : Finset K), 0∉bad →
        (∀ a∈bad, 2≤finrank K (A.map (evalRingHom a)).mulVecLin.ker) →
        q+bad.card+5≤2*g*g+5*g-1 ∧ q+bad.card+2*g+(finrank K H)*(g-1)≤2*g*g+5*g := by
  classical
  intro T₀ C₀ e c I W D T H t short split Q' D' T' A ρ E h
  let hc : h≤c := by dsimp only [h,c]; omega
  let J := PhysicalPrefix (d+1) h
  let jH := physicalPrefixInclusion (n := d+1) hc
  let x := fun i : I => P.x i.val
  let Q := Q'.toMatrix'
  let R := D'.toMatrix'
  let Tm := T'.toMatrix'
  let Xr : RatFunc K := RatFunc.X
  let σ (a : K) := parameterShift a
  obtain ⟨r,p,i,a₀,a₁,b₀,b₁,μ,ε,μ₀,rp,ri,independent,penr,scalar,final,rank,budget⟩ :=
    P.first_deficient_guarded_polynomial_profile anchor origin units endUnit top tri large near
      G ontoG L short split
  let u := ρ ∘ r
  have intDeg (p : K[X]) : (ρ p).intDegree=(p.natDegree:ℤ) := RatFunc.intDegree_polynomial
  obtain ⟨b,bezout⟩ := polynomial_profile_bezout_of_affine_pair r p i a₀ a₁ b₀ b₁ rp ri independent
  obtain ⟨n,U,M,rows,pos,_,_,_,pivot,regU,regM,pen,tr,⟨basis,rng,proj⟩,_⟩ :=
    P.first_deficient_regular_transfer_with_terminal_degree_and_final_basis anchor origin units top
      tri large near G ontoG L short split
  let j : Fin n := ⟨0,pos⟩
  have basisCol : (fun k => basis k j)∈E := by
    change LinearMap.range basis.mulVecLin=E at rng
    rw [← rng]
    refine ⟨Pi.single j 1,?_⟩
    exact Matrix.mulVec_single_one basis j
  obtain ⟨s',es⟩ := final _ basisCol
  let s := σ (-(t:K)) s'
  have shift_s : σ (t:K) s=s' := by
    change parameterShift (t:K) (parameterShift (-(t:K)) s')=s'
    rw [parameterShift_add,add_neg_cancel,parameterShift_zero]
  have profile (k : I) : U k j=s*ρ (r k) := by
    apply (σ (t:K)).injective
    rw [map_mul,shift_s]
    have fromBasis := congrArg (fun A : Matrix I (Fin n) (RatFunc K) => A k j) proj
    change basis (Fin.last t,k) j=σ (t:K) (U k j) at fromBasis
    exact (fromBasis.symm.trans (es k)).trans (congrArg (fun z => s'*z)
      (parameterShift_polynomial (t:K) (r k)).symm)
  let m₀ := jH (rows j)
  have identity : U m₀ j=1 := by
    have eq := congrArg (fun A : Matrix (Fin n) (Fin n) (RatFunc K) => A j j) pivot
    change U m₀ j=(1 : Matrix (Fin n) (Fin n) (RatFunc K)) j j at eq
    simpa only [Matrix.one_apply_eq] using eq
  have s₀ : s≠0 := by
    intro z
    rw [profile,z,zero_mul] at identity
    exact zero_ne_one identity
  have h₀ : r m₀≠0 := by
    intro z
    rw [profile,z,map_zero,mul_zero] at identity
    exact zero_ne_one identity
  let q₀ := (r m₀).natDegree
  have degMul (k : I) (k₀ : r k≠0) : (U k j).intDegree=s.intDegree+(r k).natDegree := by
    rw [profile,RatFunc.intDegree_mul s₀ (RatFunc.algebraMap_ne_zero k₀)]
    exact congrArg (fun a : ℤ => s.intDegree+a) (intDeg (r k))
  have degS : s.intDegree=-(q₀:ℤ) := by
    have eq := degMul m₀ h₀
    rw [identity,RatFunc.intDegree_one] at eq
    change 0=s.intDegree+(q₀:ℤ) at eq
    omega
  have lg : 2≤g := by omega
  have detect := P.first_deficient_terminal_errors_visible tri origin top lg near short
  obtain ⟨sh,pr,cap⟩ := physicalPrefix_errors_and_proper_clock_cap P.primitiveMatrix tri P.x P.W hc
    detect L U M regU regM pen tr
  have grow := P.first_deficient_terminal_proper_degree_two tri origin top lg near L short
    U rows pivot regU cap pen
  obtain ⟨_,unit0,_⟩ := proper_quadratic_leading_transfer x U M regM sh cap
    (fun a nz => by obtain ⟨i,_,proper,degree⟩ := grow a nz; exact ⟨i,proper,degree⟩)
  have colNZ : (Pi.single j (1:K) : Fin n → K)≠0 := by
    intro z
    have eq := congrFun z j
    change (Pi.single j (1:K) : Fin n → K) j=0 at eq
    rw [Pi.single_eq_same] at eq
    exact one_ne_zero eq
  obtain ⟨m,mh,proper,dm⟩ := grow (Pi.single j (1:K)) colNZ
  have ad : (algebraMap K (RatFunc K)) ∘ (Pi.single j (1:K) : Fin n → K)=Pi.single j 1 := by
    funext k
    by_cases eq : k=j
    · subst k
      simp
    · change (algebraMap K (RatFunc K)) ((Pi.single j (1:K) : Fin n → K) k)=
        (Pi.single j (1:RatFunc K) : Fin n → RatFunc K) k
      rw [Pi.single_eq_of_ne eq,Pi.single_eq_of_ne eq,map_zero]
  rw [ad,Matrix.mulVecLin_apply,Matrix.mulVec_single_one] at dm
  change (U m j).intDegree=2 at dm
  have m₀nz : r m≠0 := by
    intro z
    rw [profile,z,map_zero,mul_zero,RatFunc.intDegree_zero] at dm
    omega
  let q := (r m).natDegree
  have qEQ : q=q₀+2 := by
    have eq := degMul m m₀nz
    rw [degS,dm] at eq
    change (2:ℤ)=-(q₀:ℤ)+(q:ℤ) at eq
    omega
  have q2 : 2≤q := by omega
  have every (k : I) : (r k).natDegree≤q := by
    by_cases z : r k=0
    · simp [z]
    have capAll : (U k j).intDegree≤2 := by
      by_cases xp : x k=0
      · exact ((mem_regularRationalRows _).mp (rational_zeroClock_rows_regular x U M regM unit0 sh k xp) j).trans (by decide)
      · exact cap k xp j
    rw [degMul k z,degS] at capAll
    omega
  have head (k : I) (kh : k.val.val < h) : (r k).natDegree+2≤q := by
    by_cases z : r k=0
    · simpa only [z,natDegree_zero,zero_add] using q2
    have capHead : (U k j).intDegree≤0 := regU (⟨k.val,k.property.1,kh⟩ : J) j
    rw [degMul k z,degS] at capHead
    omega
  let error (k : I) : K[X] := C (x k)*(X*r k)+C (x k*ε)*r k-C μ*(X*taylor 1 (r k))
  let err := ρ ∘ error
  let a := (algebraMap K[X] (RatFunc K)) (X+C ε)
  let B := diagonal x
  have Q₀ : Q*B=Tm := (physicalPrefix_reads_as_products P.primitiveMatrix P.x P.W L).2
  have errE : err=a • rationalRead B u-(Xr*RatFunc.C μ) • parameterShiftVec I (1:K) u := by
    funext k
    have td : rationalRead B u k=x k • u k := rationalRead_diagonal_apply x u k
    simp only [Pi.sub_apply,Pi.smul_apply,parameterShiftVec_apply,smul_eq_mul]
    rw [td,RatFunc.smul_eq_C_mul]
    have s' : parameterShift (1:K) (u k)=ρ (taylor 1 (r k)) := parameterShift_polynomial 1 (r k)
    rw [s']
    change (algebraMap K[X] (RatFunc K)) (error k)=_
    have Ximage : (algebraMap K[X] (RatFunc K)) X=Xr := rfl
    change ρ (error k)=ρ (X+C ε)*(RatFunc.C (x k)*ρ (r k))-(Xr*RatFunc.C μ)*ρ (taylor 1 (r k))
    have Cimage (k : K) : ρ (C k)=RatFunc.C k := RatFunc.algebraMap_C _
    change ρ X=Xr at Ximage
    simp only [error,map_sub,map_add,map_mul,Cimage,Ximage]
    ring
  have prr : rationalRead Tm u=Xr • rationalRead R u := by
    simpa only [map_zero,add_zero] using (mem_rationalPencilKernel Tm R 0 u).mp penr
  have eqErr : rationalRead Q err=0 := by
    rw [errE,map_sub,map_smul,map_smul,← LinearMap.comp_apply,← rationalRead_mul,Q₀,prr,
      smul_comm a Xr]
    rw [show a • rationalRead R u=RatFunc.C μ • rationalRead Q (parameterShiftVec I (1:K) u) from scalar,
      smul_smul,sub_self]
  have errDeg (k : I) : (error k).natDegree≤(r k).natDegree+1 := by
    dsimp only [error]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le (p := X) (q := r k)).trans ?_)
        rw [natDegree_X,Nat.add_comm]
      · exact (natDegree_C_mul_le _ _).trans (Nat.le_succ _)
    · refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le (p := X) (q := taylor 1 (r k))).trans ?_)
      rw [natDegree_X,natDegree_taylor,Nat.add_comm]
  obtain ⟨Lift,_,exactOn,_⟩ := exists_physicalPrefix_error_lift P.W hc detect
  have rebuilt := physicalPrefix_rational_error_reconstruct P.W hc L Lift exactOn err eqErr
  change rationalRead Lift.toMatrix' (rationalRead (physicalPrefixRestriction hc).toMatrix' err)=err at rebuilt
  rw [physicalPrefixRestriction_rationalRead hc] at rebuilt
  have charge (k : J) : ((err ∘ jH) k).intDegree≤((q-1:ℕ):ℤ) := by
    change (ρ (error (jH k))).intDegree≤_
    rw [intDeg]
    have e := errDeg (jH k)
    have b := head (jH k) k.property.2
    omega
  have allCharge := rationalRead_intDegree_le Lift.toMatrix' (err ∘ jH) (by omega : 0≤((q-1:ℕ):ℤ)) charge
  rw [rebuilt] at allCharge
  have atM := allCharge m
  change (ρ (error m)).intDegree≤_ at atM
  rw [intDeg] at atM
  have below : (error m).natDegree<q := by omega
  obtain ⟨clk,εeq⟩ := polynomial_clock_shift_of_two_lost_coeffs (r m) (by omega : 0<q) (x m) μ ε μ₀ below
  refine ⟨r,m,μ,μ₀,clk,mh,q2,every,head,⟨b,bezout⟩,penr,?_,final,rank,?_⟩
  · rw [← εeq]
    exact scalar
  · exact fun bad off high => budget bad off high m m₀nz

end RKResearch.Certified.Graded.Chronological
