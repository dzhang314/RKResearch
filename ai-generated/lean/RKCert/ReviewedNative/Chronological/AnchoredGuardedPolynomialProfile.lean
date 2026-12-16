module

public import RKCert.ReviewedNative.Chronological.AnchoredPolynomialProfile
public import RKCert.ReviewedNative.Chronological.AnchoredTerminalRowDegree
public import RKCert.ReviewedNative.Chronological.AnchoredTerminalBlockGrowth
public import RKCert.ReviewedNative.Chronological.AnchoredScalarProfileEntrance
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

public section

/-! # The actual guarded final profile and its scalar numerator -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Polynomial Reverse

set_option maxHeartbeats 2400000

/-- Choose the polynomial profile of the actual guarded moving
plane using its same normalized `U` throughout. Every element of
the entire guarded chain kernel has that literal shifted final
profile; the companion primitive scalar transfer has numerator
proportional to the parameter, before the final shift. This gives
rank one and the sampled cofactor budget for every nonzero
physical polynomial coordinate, with no assumed profile. -/
theorem ResidualBand.first_deficient_guarded_polynomial_profile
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
    ∃ (r : I → K[X]) (p i : I) (a₀ a₁ b₀ b₁ μ ε : K),
      μ≠0 ∧ r p=C a₀+C a₁*X ∧ r i=C b₀+C b₁*X ∧ a₀*b₁-a₁*b₀≠0 ∧
      let u := ρ ∘ r
      u ∈ rationalPencilKernel T'.toMatrix' D'.toMatrix' 0 ∧
      ρ (X+C ε) • rationalRead D'.toMatrix' u=
        RatFunc.C μ • rationalRead Q'.toMatrix' (parameterShiftVec I (1:K) u) ∧
      (∀ w∈E, ∃ s : RatFunc K, ∀ k, w (Fin.last t,k)=s*ρ ((r k).comp (X+C (t:K)))) ∧
      finrank (RatFunc K) E=1 ∧
      ∀ (bad : Finset K), 0∉bad →
        (∀ a∈bad, 2≤finrank K (A.map (evalRingHom a)).mulVecLin.ker) →
        ∀ j, r j≠0 →
          (r j).natDegree+bad.card+5≤2*g*g+5*g-1 ∧
          (r j).natDegree+bad.card+2*g+(finrank K H)*(g-1)≤2*g*g+5*g := by
  classical
  intro T₀ C₀ e c I W D T H t short split Q' D' T' A ρ E
  let h := g*g+3*g
  let hc : h≤c := by dsimp only [h,c]; omega
  let x := fun i : I => P.x i.val
  let Kq := Q'.toMatrix'
  let Kd := D'.toMatrix'
  let Kt := T'.toMatrix'
  let τ := algebraMap K (RatFunc K)
  obtain ⟨n,U,M,rows,pos,full,unit,apart,pivot,regU,regM,pen,tr,⟨basis,rng,proj⟩,lower⟩ :=
    P.first_deficient_regular_transfer_with_terminal_degree_and_final_basis anchor origin units top
      tri large near G ontoG L short split
  let βne : Nonempty (Fin n) := ⟨⟨0,pos⟩⟩
  have lg : 2≤g := by omega
  have detect := P.first_deficient_terminal_errors_visible tri origin top lg near short
  obtain ⟨sh,pr,cap⟩ := physicalPrefix_errors_and_proper_clock_cap P.primitiveMatrix tri P.x P.W hc
    detect L U M regU regM pen tr
  have grow := P.first_deficient_terminal_proper_degree_two tri origin top lg near L short
    U rows pivot regU cap pen
  obtain ⟨injective,unit0,intertwine⟩ := proper_quadratic_leading_transfer x U M regM sh cap
    (fun a nz => by obtain ⟨i,_,proper,degree⟩ := grow a nz; exact ⟨i,proper,degree⟩)
  have law (i : {i : I // x i≠0}) (j : Fin n) :
      (properQuadraticLeading x U*regularTransferLeading M) i j=x i.val*properQuadraticLeading x U i j := by
    simpa only [Matrix.diagonal_mul] using congrArg (fun a : Matrix {i : I // x i≠0} (Fin n) K =>
      a i j) intertwine
  have jet := proper_quadratic_first_jet x U M regM sh cap
  obtain ⟨r,f,p,i,a₀,a₁,b₀,b₁,μ,ε,_,_,fnz,μnz,outer,rp,ri,independent,scalar⟩ :=
    P.first_deficient_polynomial_profile origin top tri large near units endUnit short L U M
      regU regM unit pen tr lower sh pr cap injective unit0 law jet
  let u := ρ ∘ r
  let S := rationalRowShift M
  let σ (a : K) := parameterShift a
  have out : U=vecMulVec u f := outer
  obtain ⟨j,j₀⟩ : ∃ j, f j≠0 := by
    by_contra! no
    exact fnz (funext no)
  have col (j : Fin n) : (fun k => U k j)=f j • u := by
    funext k
    have h := congrArg (fun A : Matrix I (Fin n) (RatFunc K) => A k j) out
    exact h.trans (mul_comm _ _)
  have pu : u∈rationalPencilKernel Kt Kd 0 := by
    have mem := pen j
    rw [col] at mem
    have inv := (rationalPencilKernel Kt Kd 0).smul_mem (f j)⁻¹ mem
    rwa [smul_smul,inv_mul_cancel₀ j₀,one_smul] at inv
  have shiftedOut (a : K) : U.map (σ a)=vecMulVec (σ a ∘ u) (σ a ∘ f) := by
    rw [out]
    ext k j
    exact map_mul (σ a) (u k) (f j)
  have mv : Kq.map τ*(U.map (σ (1:K)))*M=Kt.map τ*U := tr
  rw [shiftedOut,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul] at mv
  conv_rhs at mv => rw [out,Matrix.mul_vecMulVec]
  have eq (k : κ) :
      rationalRead Kq (parameterShiftVec I (1:K) u) k*S f j=rationalRead Kt u k*f j := by
    have hu : parameterShiftVec I (1:K) u=σ (1:K) ∘ u :=
      funext fun k => parameterShiftVec_apply (1:K) u k
    change rationalRead Kq (parameterShiftVec I (1:K) u) k*rationalRowShift M f j=_
    rw [hu,rationalRowShift_apply]
    exact congrArg (fun A : Matrix κ (Fin n) (RatFunc K) => A k j) mv
  have pd : rationalRead Kt u=(RatFunc.X : RatFunc K) • rationalRead Kd u := by
    simpa only [map_zero,add_zero] using (mem_rationalPencilKernel Kt Kd 0 u).mp pu
  have sc : ρ (X+C ε)*S f j=((RatFunc.X : RatFunc K)*RatFunc.C μ)*f j := congrFun scalar j
  have read : ρ (X+C ε) • rationalRead Kd u=
      RatFunc.C μ • rationalRead Kq (parameterShiftVec I (1:K) u) := by
    funext k
    let q := rationalRead Kq (parameterShiftVec I (1:K) u) k
    let t := rationalRead Kt u k
    let b := rationalRead Kd u k
    let Xr : RatFunc K := RatFunc.X
    let l := ρ (X+C ε)
    let a := RatFunc.C μ
    change l*b=a*q
    have eqd : t=Xr*b := congrFun pd k
    have e := eq k
    change q*S f j=t*f j at e
    have s : l*S f j=Xr*a*f j := sc
    apply mul_left_cancel₀ (mul_ne_zero (show Xr≠0 from RatFunc.X_ne_zero) j₀)
    calc
      _ = l*(t*f j) := by rw [eqd]; ring
      _ = q*(l*S f j) := by rw [← e]; ring
      _ = _ := by rw [s]; ring
  let r' : I → K[X] := fun k => (r k).comp (X+C (t:K))
  have final : ∀ w∈E, ∃ s : RatFunc K, ∀ k, w (Fin.last t,k)=s*ρ (r' k) := by
    intro w hw
    change LinearMap.range basis.mulVecLin=E at rng
    obtain ⟨a,ha⟩ := LinearMap.mem_range.mp (rng.symm ▸ hw)
    let s := (σ (t:K) ∘ f) ⬝ᵥ a
    refine ⟨s,?_⟩
    intro k
    rw [← congrFun ha (Fin.last t,k)]
    change (basis.submatrix (fun k : I => (Fin.last t,k)) id *ᵥ a) k=_
    rw [proj,shiftedOut,Matrix.vecMulVec_mulVec]
    change (σ (t:K) (ρ (r k)))*s=s*ρ ((r k).comp (X+C (t:K)))
    have eq : σ (t:K) (ρ (r k))=ρ ((r k).comp (X+C (t:K))) := parameterShift_polynomial _ _
    rw [eq,mul_comm]
  have shift_affine {k : I} {u v : K} (e : r k=C u+C v*X) :
      r' k=C (u+v*(t:K))+C v*X := by
    change (r k).comp (X+C (t:K))=_
    rw [e,add_comp,mul_comp,C_comp,C_comp,X_comp,mul_add,← C_mul,map_add]
    ring
  have shift_ind : (a₀+a₁*(t:K))*b₁-a₁*(b₀+b₁*(t:K))≠0 := by
    rw [show (a₀+a₁*(t:K))*b₁-a₁*(b₀+b₁*(t:K))=a₀*b₁-a₁*b₀ by ring]
    exact independent
  have shift_ne (j : I) (nz : r j≠0) : r' j≠0 := by
    intro z
    have e : σ (t:K) (ρ (r j))=ρ (r' j) := parameterShift_polynomial _ _
    rw [z,map_zero] at e
    exact RatFunc.algebraMap_ne_zero nz ((σ (t:K)).injective (e.trans (map_zero _).symm))
  have deg (j : I) : (r' j).natDegree=(r j).natDegree := by
    change ((r j).comp (X+C (t:K))).natDegree=_
    rw [natDegree_comp,natDegree_X_add_C,mul_one]
  have cofactor (bad : Finset K) (off : 0∉bad)
      (high : ∀ a∈bad, 2≤finrank K (A.map (evalRingHom a)).mulVecLin.ker)
      (j : I) (jnz : r j≠0) :=
    P.first_deficient_cofactor_of_affine_final_span anchor origin units top tri large near
      G ontoG L short split bad r' j p i _ _ _ _ off high (shift_ne j jnz) final
      (shift_affine rp) (shift_affine ri) shift_ind
  have pnz : r p≠0 := by
    intro zero
    rw [zero] at rp
    have a00 : a₀=0 := by
      have eq := congrArg (fun u : K[X] => u.eval 0) rp
      simpa only [eval_zero,eval_add,eval_mul,eval_C,eval_X,mul_zero,add_zero,eq_comm] using eq
    have a10 : a₁=0 := by
      have eq := congrArg (fun u : K[X] => u.eval 1) rp
      simpa only [eval_zero,eval_add,eval_mul,eval_C,eval_X,mul_one,a00,zero_add,eq_comm] using eq
    exact independent (by simp [a00,a10])
  refine ⟨r,p,i,a₀,a₁,b₀,b₁,μ,ε,μnz,rp,ri,independent,pu,read,final,?_,?_⟩
  · exact (cofactor ∅ (by simp) (by simp) p pnz).1
  · intro bad off high j jnz
    have bounded := (cofactor bad off high j jnz).2
    rwa [deg] at bounded

end RKResearch.Certified.Graded.Chronological
