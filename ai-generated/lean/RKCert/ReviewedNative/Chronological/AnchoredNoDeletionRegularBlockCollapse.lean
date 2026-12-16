module

public import RKCert.ReviewedNative.Chronological.AnchoredPrecedingPrimitiveHeadLine
public import RKCert.ReviewedNative.Chronological.AnchoredTerminalGuardedDegree
import RKCert.ReviewedNative.Chronological.AnchoredRegularPrefixErrors
import RKCert.ReviewedNative.Chronological.RationalSignedBlockCollapse
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

public section

/-! # The actual no-deletion preceding block has zero regular state -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Reverse

variable {K : Type*} [Field K]

set_option maxHeartbeats 1000000

private theorem regular_supported_preceding_block_zero
    {n a b : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (M : Matrix (Fin n) (Fin n) K) (tri : ∀ i j, i.val<j.val → M i j=0)
    (x : Fin n → K) (W : Submodule K (Fin n → K)) (ab : a≤b) (a0 : 0<a)
    (equal : finrank K (prefixErrors W a)=finrank K (prefixErrors W b))
    (support : (prefixPrimitive M W b).ker≤(physicalPrefixRestriction ab).ker)
    (U : Matrix (PhysicalPrefix n b) β (RatFunc K)) (G : Matrix β β (RatFunc K))
    (unit : IsUnit G) (regG : ∀ i j, (G i j).intDegree≤0)
    (regU : ∀ i j, (U i j).intDegree≤0)
    (guard : ∀ (i : PhysicalPrefix n b) (q : ℤ), q≤0 →
      (∀ j, U i j=0 ∨ (U i j).intDegree≤q) →
      (∃ j, U i j≠0 ∧ (U i j).intDegree=q) →
      (∀ j, rationalGrowthBelow (rationalRowShift G (U i) j-RatFunc.C (x i.val)*U i j) (q-1)) →
      False) :
    let I := PhysicalPrefix n b
    let J := PhysicalInterval n a b
    let F := M.submatrix (Subtype.val : J → Fin n) Subtype.val
    let y := fun j : J => x j.val
    F.mulVecLin.ker=LinearMap.range F.mulVecLin →
    (∀ v, F.mulVecLin (y*v)=y*F.mulVecLin v) →
    let LB := (Module.finBasis K ((I → K) ⧸ prefixErrors W b)).equivFun
    let QB := (LB.toLinearMap.comp (prefixErrors W b).mkQ).toMatrix'
    let DB := (LB.toLinearMap.comp (prefixPrimitive M W b)).toMatrix'
    let TB := (LB.toLinearMap.comp (prefixClock x W b)).toMatrix'
    let τ := algebraMap K (RatFunc K)
    TB.map τ*U=(RatFunc.X : RatFunc K) • (DB.map τ*U) →
    QB.map τ*U.map (parameterShift (1:K))*G=TB.map τ*U →
    U=0 := by
  classical
  intro I J L y full commute LB QB DB TB τ pencil transfer
  let A := PhysicalPrefix n a
  let h := physicalPrefixInclusion (n := n) ab
  let f := physicalIntervalInclusion (n := n) (c := b) a0
  let LA := (Module.finBasis K ((A → K) ⧸ prefixErrors W a)).equivFun
  let DA := (LA.toLinearMap.comp (prefixPrimitive M W a)).toMatrix'
  let TA := (LA.toLinearMap.comp (prefixClock x W a)).toMatrix'
  let C := diagonal y
  let Cₐ := diagonal (fun i : A => x i.val)
  let CX := diagonal (fun i : I => x i.val)
  let M' : Matrix I I K := M.submatrix Subtype.val Subtype.val
  let L₀ := M'.submatrix f h
  let L₁ := M'.submatrix h h
  obtain ⟨E,into,exactOn,sectionOn⟩ := exists_physicalPrefix_error_lift W ab
    (prefix_errors_disjoint_of_equal_finrank W ab equal)
  let F := E.toMatrix'.submatrix f id
  let Cpl := L₀-F*L₁
  let H := U.submatrix h id
  let V := U.submatrix f id
  let σ := parameterShift (1:K)
  let s : RatFunc K := RatFunc.X⁻¹
  let SU := U.map σ*G
  let SH := H.map σ*G
  let SV := V.map σ*G
  have nil : L*L=0 := by
    apply Matrix.toLin'.injective
    change (L*L).mulVecLin=(0 : Matrix J J K).mulVecLin
    rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_zero]
    exact LinearMap.ext (fun v => LinearMap.mem_ker.mp (full.ge (LinearMap.mem_range_self _ v)))
  have clockMap : C.mulVecLin=LinearMap.mulLeft K y := LinearMap.ext (fun v =>
    funext (Matrix.mulVec_diagonal y v))
  have comm : L*C=C*L := by
    apply Matrix.toLin'.injective
    change (L*C).mulVecLin=(C*L).mulVecLin
    rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_mul,clockMap]
    exact LinearMap.ext commute
  have dk : DA.mulVecLin.ker=(prefixPrimitive M W a).ker := by
    have eq : DA.mulVecLin=LA.toLinearMap.comp (prefixPrimitive M W a) :=
      LinearMap.ext (fun v => LinearMap.toMatrix'_mulVec _ v)
    rw [eq,LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr LA.injective)]
  have detect : Disjoint DA.mulVecLin.ker (L*Cpl).mulVecLin.ker := by
    rw [dk]
    exact physicalPrefix_supported_coupling_detect M tri W ab a0 E into sectionOn
      (fun w hw => LinearMap.mem_ker.mp (support hw)) full
  have pen : ∀ j, (fun i => U i j)∈rationalPencilKernel TB DB 0 := by
    apply (rationalPencil_columns_iff_matrix TB DB 0 U).mpr
    simpa only [map_zero,add_zero] using pencil
  have cut (j : β) :=
    physicalPrefix_rational_block_equation M tri x W ab a0 LB LA E exactOn (fun i => U i j) (pen j)
  have head (j : β) : (fun i => H i j)∈rationalPencilKernel TA DA 0 := (cut j).1
  have aff : C.map τ*V-(RatFunc.X : RatFunc K) • (L.map τ*V)=
      (F*Cₐ).map τ*H+(RatFunc.X : RatFunc K) • (Cpl.map τ*H) := by
    ext i j
    exact congrFun (cut j).2 i
  let err := SU-CX.map τ*U
  have clk : QB*CX=TB := (physicalPrefix_reads_as_products M x W LB).2
  have qErr : QB.map τ*err=0 := by
    change QB.map τ*(U.map σ*G-CX.map τ*U)=0
    rw [Matrix.mul_sub,← Matrix.mul_assoc (QB.map τ) (CX.map τ) U,← Matrix.map_mul,clk]
    exact sub_eq_zero.mpr (by simpa only [← Matrix.mul_assoc] using transfer)
  have eh : err.submatrix h id=SH-Cₐ.map τ*H := by
    ext i j
    change SU (h i) j-(CX.map τ*U) (h i) j=SH i j-(Cₐ.map τ*H) i j
    congr 1
    change rationalRead CX (fun k => U k j) (h i)=rationalRead Cₐ (fun k => H k j) i
    rw [rationalRead_diagonal_apply,rationalRead_diagonal_apply]
    rfl
  have ef : err.submatrix f id=SV-C.map τ*V := by
    ext i j
    change SU (f i) j-(CX.map τ*U) (f i) j=SV i j-(C.map τ*V) i j
    congr 1
    change rationalRead CX (fun k => U k j) (f i)=rationalRead C (fun k => V k j) i
    rw [rationalRead_diagonal_apply,rationalRead_diagonal_apply]
    rfl
  have clock : SV-C.map τ*V=F.map τ*(SH-Cₐ.map τ*H) := by
    have q := (physicalPrefix_rational_error_matrix_split M tri x W ab a0 LA LB E exactOn err qErr).2
    change err.submatrix f id=F.map τ*err.submatrix h id at q
    rwa [ef,eh] at q
  have primitive : L.map τ*V+Cpl.map τ*H=s • (SV-F.map τ*SH) := by
    have aAff : (RatFunc.X : RatFunc K) • (L.map τ*V+Cpl.map τ*H)=
        C.map τ*V-F.map τ*(Cₐ.map τ*H) := by
      rw [smul_add,← Matrix.mul_assoc (F.map τ) (Cₐ.map τ) H,← Matrix.map_mul]
      calc
        _ = (RatFunc.X : RatFunc K) • (L.map τ*V)+
          ((F*Cₐ).map τ*H+(RatFunc.X : RatFunc K) • (Cpl.map τ*H))-(F*Cₐ).map τ*H := by abel
        _ = _ := by rw [← aff]; abel
    have step : (RatFunc.X : RatFunc K) • (L.map τ*V+Cpl.map τ*H)=SV-F.map τ*SH := by
      rw [aAff]
      calc
        _ = (F.map τ*SH-F.map τ*(Cₐ.map τ*H))+C.map τ*V-F.map τ*SH := by abel
        _ = _ := by rw [← Matrix.mul_sub,← clock]; abel
    have eq := congrArg (fun N : Matrix J β (RatFunc K) => s • N) step
    rw [smul_smul,inv_mul_cancel₀ RatFunc.X_ne_zero,one_smul] at eq
    exact eq
  obtain ⟨hz,vz⟩ := rational_regular_full_block_collapse TA DA Cₐ L y Cpl F G H V unit regG
    (fun i j => regU (f i) j) nil comm detect head (fun i => guard (f i)) primitive clock
  ext i j
  obtain ⟨k,rfl⟩ := (physicalPrefixSplit ab a0).surjective i
  rcases k with k | k
  · exact congrArg (fun T : Matrix A β (RatFunc K) => T k j) hz
  · exact congrArg (fun T : Matrix J β (RatFunc K) => T k j) vz

/-- The same no-deletion regular collapse, assuming the actual
unchanged terminal cut and the paid signed-degree factor. No
lower bound on the total bank width enters the block proof. -/
theorem ResidualBand.first_deficient_no_deletion_regular_block_collapses_at_terminal_cut
    {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]
    {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g)
    (paidGrade : ∀ k : ℤ, -(↑(2*g*g+5*g-2) : ℤ)≤k → k≤0 → (k:K)-2≠0)
    (a b : ℕ) (ab : a≤b) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ annih P.W)
    let h := g*g+3*g
    let c := g*g+5*g
    let hc : h≤c := by dsimp only [h,c]; omega
    let I := PhysicalPrefix (d+1) c
    let x := fun i : I => P.x i.val
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T₀ 0 (e (g-1)+1) (e g)<g → e (g+1)=c →
    finrank K (prefixErrors P.W b)=g-1 →
    ∀ (L : ((I → K) ⧸ prefixErrors P.W c) ≃ₗ[K] (κ → K))
      (U : Matrix I β (RatFunc K)) (G : Matrix β β (RatFunc K)),
    let Q := (L.toLinearMap.comp (prefixErrors P.W c).mkQ).toMatrix'
    let D := (L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock P.x P.W c)).toMatrix'
    let τ := algebraMap K (RatFunc K)
    (∀ i : PhysicalPrefix (d+1) h, ∀ j, (U (physicalPrefixInclusion hc i) j).intDegree≤0) →
    (∀ i j, (G i j).intDegree≤0) →
    IsUnit G →
    (∀ j, (fun i => U i j)∈rationalPencilKernel T D 0) →
    Q.map τ * U.map (parameterShift (1:K))*G=T.map τ*U →
    (∀ (u : I → K) (j : β), ((τ ∘ u) ᵥ* U) j≠0 →
      -(↑(2*g*g+5*g-2) : ℤ)≤(((τ ∘ u) ᵥ* U) j).intDegree) →
    let V₂ := properQuadraticLeading x U
    let V₁ := properQuadraticFirstJet x U
    let G₀ := regularTransferLeading G
    let G₁ := regularTransferFirstJet G
    Function.Injective V₂.mulVecLin →
    IsUnit G₀ →
    (∀ i j, (V₂*G₀) i j=x i.val*V₂ i j) →
    (∀ i j, ((V₁+(2:K) • V₂)*G₀+V₂*G₁) i j=x i.val*V₁ i j) →
    ∃ bc : b≤c, U.submatrix (physicalPrefixInclusion bc) id=0 := by
  classical
  intro T₀ C₀ e h c hc I x ha hb short cut rankB L U G Q D T τ regHead regG
    rationalUnit pen tr lower V₂ V₁ G₀ G₁ inj unit law jet
  let flag := P.anchored_rows (e := 0) tri origin top
  have cn : c≤d+1 := cut ▸ (rowEnd_le (T := T₀) (Y := C₀ ⊓ annih P.W) (g+1))
  have inc : e (g+1)+0≤d+1 := by rw [Nat.add_zero,cut]; exact cn
  have endPaid := flag.paid (e (g+1)) inc
  change e (g+1)+0≤rowKappa T₀ C₀ 0 (e (g+1))+(g+1) at endPaid
  have endRank : g*g+4*g≤rowKappa T₀ C₀ 0 (e (g+1))+1 := by
    rw [Nat.add_zero,cut] at endPaid
    rw [cut]
    change g*g+5*g≤rowKappa T₀ C₀ 0 c+(g+1) at endPaid
    omega
  obtain ⟨_,pc,levelA,flat₂,qa,qb,ingress,_,_,_,_,entry₂,_,paid₂,_⟩ :=
    flag.first_deficient_cuts_of_terminal_rank large endRank short
  have hcut : e g+1=h := by
    have count := (P.weak_plateau_detection tri origin top (Nat.succ_pos _) pc
      (rowEnd_le _) flat₂ paid₂.ge le_rfl (pc.trans (rowEnd_le _))).2.1
    change rowKappa T₀ C₀ 0 (e g+1)+g+1=e g+1 at count
    change rowKappa T₀ C₀ 0 (e g+1)=g*g+2*g-1 at entry₂
    rw [entry₂] at count
    have pos : 0<g*g := Nat.mul_pos (by omega) (by omega)
    dsimp only [h]
    omega
  have bh : b≤h := by
    rw [hb,← hcut]
    exact (rowEnd_mono (T := T₀) (Y := C₀ ⊓ annih P.W) (Nat.sub_le g 1)).trans (Nat.le_succ _)
  let bc := bh.trans hc
  let B := PhysicalPrefix (d+1) b
  let iB := physicalPrefixInclusion (n := d+1) bc
  let UB := U.submatrix iB id
  let LB := (Module.finBasis K ((B → K) ⧸ prefixErrors P.W b)).equivFun
  have penCol : T.map τ*U=(RatFunc.X : RatFunc K) • (D.map τ*U) := by
    simpa only [map_zero,add_zero] using (rationalPencil_columns_iff_matrix T D 0 U).mp pen
  have step := physicalPrefix_rational_matrix_transfer_restrict P.primitiveMatrix tri P.x P.W bc LB L
    U G penCol tr
  have regUB (i : B) (j : β) : (UB i j).intDegree≤0 := regHead (physicalPrefixInclusion bh i) j
  have guard (i : B) (k : ℤ) (nonpos : k≤0) (rowCap : ∀ j, UB i j=0 ∨ (UB i j).intDegree≤k)
      (peak : ∃ j, UB i j≠0 ∧ (UB i j).intDegree=k)
      (tiny : ∀ j, rationalGrowthBelow
        (rationalRowShift G (UB i) j-RatFunc.C (P.x i.val)*UB i j) (k-1)) : False := by
    obtain ⟨j,nz,deg⟩ := peak
    let coeff : I → K := Pi.single (iB i) 1
    have axis : τ ∘ coeff=(Pi.single (iB i) (1:RatFunc K) : I → RatFunc K) := by
      funext k
      change τ ((Pi.single (iB i) (1:K) : I → K) k)=(Pi.single (iB i) (1:RatFunc K) : I → RatFunc K) k
      by_cases hit : k=iB i
      · rw [hit,Pi.single_eq_same,Pi.single_eq_same,map_one]
      · rw [Pi.single_eq_of_ne hit,Pi.single_eq_of_ne hit,map_zero]
    have rowEq : (τ ∘ coeff) ᵥ* U=UB i := by
      rw [axis,Matrix.single_one_vecMul]
      rfl
    have low := lower coeff j (by rwa [rowEq])
    rw [rowEq,deg] at low
    have guard := paidGrade k low nonpos
    exact rational_clock_no_two_lower_grades _ _ _ G regG (P.x i.val) (UB i) k rowCap
      ⟨j,nz,deg⟩ tiny guard inj unit law jet
  have a0 : 0<a := by rw [ha]; exact Nat.succ_pos _
  have last : b≤d+1 := hb ▸ rowEnd_le _
  obtain ⟨lowRank,monoRank,_,_,_,size⟩ :=
    P.first_deficient_preceding_error_dimensions_at_terminal_cut origin top tri large short cut
  change g-1≤finrank K (prefixErrors P.W (e (g-2)+1)) at lowRank
  change finrank K (prefixErrors P.W (e (g-2)+1))≤finrank K (prefixErrors P.W (e (g-1))) at monoRank
  change e (g-1)=(e (g-2)+1)+2*(g-1)+
    (finrank K (prefixErrors P.W (e (g-1)))-finrank K (prefixErrors P.W (e (g-2)+1))) at size
  rw [← ha] at lowRank
  rw [← ha,← hb,rankB] at monoRank
  have rankA : finrank K (prefixErrors P.W a)=g-1 := le_antisymm monoRank lowRank
  have equal := rankA.trans rankB.symm
  rw [← ha,← hb,equal,Nat.sub_self,add_zero] at size
  have ge : g-2+1=g-1 := by omega
  have present : e (g-2)<e (g-2+1) := by
    rw [ge,← hb]
    change e (g-2)+1≤b
    rwa [← ha]
  obtain ⟨_,levelB,_,_,_,_,_⟩ := flag.weak_block present
  change rowLevel T₀ (C₀ ⊓ annih P.W) 0 (e (g-2)+1)=g-1 at levelA
  change rowLevel T₀ (C₀ ⊓ annih P.W) 0 (e (g-2+1))=g-2+1 at levelB
  rw [← ha] at levelA
  rw [ge,← hb] at levelB
  have flat := levelA.trans levelB.symm
  change rowKappa T₀ C₀ 0 (e (g-2)+1)=(g-1)*(g-1) at qa
  change rowKappa T₀ C₀ 0 (e (g-1))=g*g-1 at qb
  change rowIngress T₀ 0 (e (g-2)+1) (e (g-1))=g-1 at ingress
  rw [← ha] at qa
  rw [← hb] at qb
  rw [← ha,← hb] at ingress
  have sq : (g-1)*(g-1)+2*(g-1)+1=g*g := by
    calc
      _ = ((g-1)+1)*((g-1)+1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤g)]
  have dense : rowKappa T₀ C₀ 0 b=rowKappa T₀ C₀ 0 a+2*(g-1) := by
    rw [qa,qb,← sq,Nat.add_sub_cancel]
  let J := PhysicalInterval (d+1) a b
  let B' : Matrix J J K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
  let y := fun i : J => P.x i.val
  have topDim : finrank K (⊤ : Submodule K (J → K))=2*(g-1) := by
    have card : Fintype.card J=b-a := physical_block_card ab last
    rw [finrank_top,finrank_fintype_fun_eq_card,card,size,Nat.add_sub_cancel_left]
  obtain ⟨_,img,kernel,dim,comm⟩ := AnchoredRows.full_block_in_carrier P.x T₀ P.primitiveMatrix
    flag tri a0 ab last flat dense ingress.le ⊤ le_top le_top topDim
  rw [Submodule.map_top] at img
  rw [top_inf_eq] at kernel
  have commute (v : J → K) : B'.vecMulLinear (y*v)=y*B'.vecMulLinear v :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp (comm (show v∈(⊤ : Submodule K (J → K)) from Submodule.mem_top)))
  obtain ⟨full,dimBlock,commuteCol⟩ := full_block_columns B' y
    ⟨kernel.trans img.symm,kernel ▸ dim,commute⟩
  let R := physicalPrefixRestriction (K := K) (n := d+1) ab
  let DB := prefixPrimitive P.primitiveMatrix P.W b
  have dimDB : finrank K DB.ker=g-1 :=
    (P.anchored_prefix_primitive_duality origin top tri (a0.trans_le ab) last).2.1.trans rankB
  have low := physicalPrefix_block_kernel_finrank_le_supported P.primitiveMatrix tri P.W ab a0
  have dimSupp : finrank K DB.ker≤finrank K (DB.ker ⊓ R.ker : Submodule K (B → K)) :=
    dimDB ▸ (dimBlock ▸ low)
  have eqSupp : DB.ker ⊓ R.ker=DB.ker := Submodule.eq_of_le_of_finrank_le inf_le_left dimSupp
  have support : DB.ker≤R.ker := eqSupp ▸ inf_le_right
  exact ⟨bc,regular_supported_preceding_block_zero P.primitiveMatrix tri P.x P.W ab a0
    equal support UB G rationalUnit regG regUB guard full commuteCol step.1 step.2⟩

/-- In the actual no-deletion allocation u=v=g−1, the original
preceding prefix of the same regular terminal U is zero. Unlike the
early-pivot case, there is no invisible line to subtract and no
changed state basis. This uses the same explicit endpoint unit of
the terminal two-grade prohibition. -/
theorem ResidualBand.first_deficient_no_deletion_regular_block_collapses_of_two
    {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]
    {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (near : 2*g*g+5*g≤d+1)
    (units : ∀ n : ℕ, 0<n → n≤d → (n:K)≠0) (endUnit : ((d+1:ℕ):K)≠0)
    (a b : ℕ) (ab : a≤b) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ annih P.W)
    let h := g*g+3*g
    let c := g*g+5*g
    let hc : h≤c := by dsimp only [h,c]; omega
    let I := PhysicalPrefix (d+1) c
    let x := fun i : I => P.x i.val
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T₀ 0 (e (g-1)+1) (e g)<g →
    finrank K (prefixErrors P.W a)=g-1 →
    finrank K (prefixErrors P.W b)=g-1 →
    ∀ (L : ((I → K) ⧸ prefixErrors P.W c) ≃ₗ[K] (κ → K))
      (U : Matrix I β (RatFunc K)) (G : Matrix β β (RatFunc K)),
    let Q := (L.toLinearMap.comp (prefixErrors P.W c).mkQ).toMatrix'
    let D := (L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock P.x P.W c)).toMatrix'
    let τ := algebraMap K (RatFunc K)
    (∀ i : PhysicalPrefix (d+1) h, ∀ j, (U (physicalPrefixInclusion hc i) j).intDegree≤0) →
    (∀ i j, (G i j).intDegree≤0) →
    IsUnit G →
    (∀ j, (fun i => U i j)∈rationalPencilKernel T D 0) →
    Q.map τ * U.map (parameterShift (1:K))*G=T.map τ*U →
    (∀ (u : I → K) (j : β), ((τ ∘ u) ᵥ* U) j≠0 →
      -(↑(2*g*g+5*g-2) : ℤ)≤(((τ ∘ u) ᵥ* U) j).intDegree) →
    let V₂ := properQuadraticLeading x U
    let V₁ := properQuadraticFirstJet x U
    let G₀ := regularTransferLeading G
    let G₁ := regularTransferFirstJet G
    Function.Injective V₂.mulVecLin →
    IsUnit G₀ →
    (∀ i j, (V₂*G₀) i j=x i.val*V₂ i j) →
    (∀ i j, ((V₁+(2:K) • V₂)*G₀+V₂*G₁) i j=x i.val*V₁ i j) →
    ∃ bc : b≤c, U.submatrix (physicalPrefixInclusion bc) id=0 := by
  intro T₀ C₀ e h c hc I x ha hb short _ rankB
  let flag := P.anchored_rows (e := 0) tri origin top
  obtain ⟨nd,_,_,_,_,_,_,_,_,endDim,endIngress,_⟩ := flag.first_deficient large near short
  have arrive : e g < e (g+1) := (flag.weak_two_slack (by omega : g<2*g) near).1
  obtain ⟨headLevel,terminalLevel,_,_,_,_,_⟩ := flag.weak_block arrive
  have cn : e (g+1)≤d+1 := rowEnd_le _
  have count := (P.weak_plateau_detection tri origin top (Nat.succ_pos _) arrive cn
    (headLevel.trans terminalLevel.symm) endIngress.ge arrive cn).2.1
  change rowKappa T₀ C₀ 0 (e (g+1))+g+1=e (g+1) at count
  change rowKappa T₀ C₀ 0 (e (g+1))=g*g+4*g-1 at endDim
  have cut : e (g+1)=c := by dsimp only [c]; omega
  have posD : 0<d := by
    have prod : 0<g*g := Nat.mul_pos (by omega) (by omega)
    omega
  have pred : 2*g*g+5*g-2=d-1 := by omega
  have grade (k : ℤ) (low : -(↑(2*g*g+5*g-2) : ℤ)≤k) (nonpos : k≤0) : (k:K)-2≠0 := by
    rw [pred] at low
    exact degree_two_guard posD units endUnit low nonpos
  exact P.first_deficient_no_deletion_regular_block_collapses_at_terminal_cut origin top tri
    large grade a b ab ha hb short cut rankB

theorem ResidualBand.first_deficient_no_deletion_regular_block_collapses
    {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]
    {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1)
    (units : ∀ n : ℕ, 0<n → n≤d → (n:K)≠0) (endUnit : ((d+1:ℕ):K)≠0)
    (a b : ℕ) (ab : a≤b) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ annih P.W)
    let h := g*g+3*g
    let c := g*g+5*g
    let hc : h≤c := by dsimp only [h,c]; omega
    let I := PhysicalPrefix (d+1) c
    let x := fun i : I => P.x i.val
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T₀ 0 (e (g-1)+1) (e g)<g →
    finrank K (prefixErrors P.W a)=g-1 →
    finrank K (prefixErrors P.W b)=g-1 →
    ∀ (L : ((I → K) ⧸ prefixErrors P.W c) ≃ₗ[K] (κ → K))
      (U : Matrix I β (RatFunc K)) (G : Matrix β β (RatFunc K)),
    let Q := (L.toLinearMap.comp (prefixErrors P.W c).mkQ).toMatrix'
    let D := (L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock P.x P.W c)).toMatrix'
    let τ := algebraMap K (RatFunc K)
    (∀ i : PhysicalPrefix (d+1) h, ∀ j, (U (physicalPrefixInclusion hc i) j).intDegree≤0) →
    (∀ i j, (G i j).intDegree≤0) →
    IsUnit G →
    (∀ j, (fun i => U i j)∈rationalPencilKernel T D 0) →
    Q.map τ * U.map (parameterShift (1:K))*G=T.map τ*U →
    (∀ (u : I → K) (j : β), ((τ ∘ u) ᵥ* U) j≠0 →
      -(↑(2*g*g+5*g-2) : ℤ)≤(((τ ∘ u) ᵥ* U) j).intDegree) →
    let V₂ := properQuadraticLeading x U
    let V₁ := properQuadraticFirstJet x U
    let G₀ := regularTransferLeading G
    let G₁ := regularTransferFirstJet G
    Function.Injective V₂.mulVecLin →
    IsUnit G₀ →
    (∀ i j, (V₂*G₀) i j=x i.val*V₂ i j) →
    (∀ i j, ((V₁+(2:K) • V₂)*G₀+V₂*G₁) i j=x i.val*V₁ i j) →
    ∃ bc : b≤c, U.submatrix (physicalPrefixInclusion bc) id=0 := by
  exact P.first_deficient_no_deletion_regular_block_collapses_of_two origin top tri (by omega : 2≤g) near units endUnit a b ab

end RKResearch.Certified.Graded.Chronological
