module

public import RKCert.ReviewedNative.Chronological.AnchoredThirdGainAllDead
public import RKCert.ReviewedNative.Chronological.AnchoredSupportedStableTransfer
public import RKCert.ReviewedNative.Chronological.AnchoredSupportedMixedTransfer
import RKCert.ReviewedNative.Chronological.AnchoredBlockColumns
import Lean.Elab.Tactic.Omega

public section

/-! # The actual short supported mixed allocations at grade eighteen -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Reverse

set_option maxHeartbeats 2700000

/-- All actual supported mixed grade-eighteen banks ending by
cut fifteen are impossible. When the terminal block has exactly
two rows, a proper coordinate gives a live joint-kernel direction;
if there is no such coordinate, use the finite all-dead proof. -/
theorem ResidualBand.anchored_third_gain_supported_mixed_no_bank
    {K : Type*} [Field K] {a b p c : ℕ} (P : ResidualBand K 17 2)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤17 → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (a₀ : 0<a) (ab : a≤b) (bp : b≤p) (pc : p≤c) (last : c≤15) (widthLast : 2≤c-p) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    rowLevel T₀ Y 0 a=rowLevel T₀ Y 0 b → rowLevel T₀ Y 0 p=rowLevel T₀ Y 0 c →
    2≤rowIngress T₀ 0 a b → 2≤rowIngress T₀ 0 p c →
    (b=a+4 ∨ c=p+4) → False := by
  classical
  intro T₀ C₀ Y flat₁ flat₂ paid₁ paid₂ wide
  let bc := bp.trans pc
  let ac := ab.trans bc
  let p₀ := a₀.trans_le (ab.trans bp)
  have tail : c≤18 := last.trans (by decide)
  let I := PhysicalPrefix 18 c
  let J := PhysicalInterval 18 p c
  let Db := prefixPrimitive P.primitiveMatrix P.W c
  let Tb := prefixClock P.x P.W c
  let H := Db.ker ⊓ Tb.ker
  have live : finrank K H<2 := by
    by_cases bigger : 2<c-p
    · exact (P.anchored_supported_terminal_clock_kernel tri origin top anchor units p₀ pc tail flat₂ paid₂).2 bigger
    · have exactSize : c=p+2 := by omega
      by_cases allDead : ∀ i : J, P.x i.val=0
      · exact (P.anchored_third_gain_all_dead_terminal anchor origin units top tri
          a₀ ab bp pc last exactSize allDead flat₁ flat₂ paid₁ paid₂).elim
      · have proper : ∃ i : J, P.x i.val≠0 := by
          by_contra! none
          exact allDead none
        obtain ⟨j,jNZ⟩ := proper
        let B : Matrix J J K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
        let y (i : J) := P.x i.val
        let x (i : I) := P.x i.val
        let f := physicalIntervalInclusion (n := 18) (c := c) p₀
        let E := extendColumn (K := K) f
        obtain ⟨ker,dimD,_⟩ := P.anchored_supported_block_kernel tri origin top p₀ pc tail flat₂ paid₂
        change Db.ker=B.mulVecLin.ker.map E at ker
        change finrank K Db.ker=2 at dimD
        obtain ⟨stable,_,square,comm,rowdim⟩ :=
          P.anchored_supported_terminal_clock_geometry tri origin top anchor units p₀ pc tail flat₂ paid₂
        obtain ⟨_,dimCol,_⟩ := block_columns_of_row_square_zero B y ⟨square,rowdim,comm⟩
        have dimJ : Fintype.card J=2 := by
          rw [physical_block_card pc tail]
          omega
        have whole : B.mulVecLin.ker=⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          rw [dimCol,finrank_fintype_fun_eq_card,dimJ]
        let u : J → K := Pi.single j 1
        have hu : u∈B.mulVecLin.ker := by rw [whole]; exact Submodule.mem_top
        have extU : E u∈Db.ker := ker.symm ▸ Submodule.mem_map_of_mem hu
        have ux : x*E u∈Db.ker := stable _ extU
        have read := (P.weak_plateau_detection tri origin top a₀ ab (bc.trans tail) flat₁ paid₁ le_rfl
          (ac.trans tail)).2.2
        have detect := P.prefix_primitive_disjoint_of_head_read tri origin ac read
        by_contra! h
        have dead : H=Db.ker := Submodule.eq_of_le_of_finrank_le inf_le_left (dimD.trans_le h)
        have huH : E u∈H := dead.symm ▸ extU
        have eqT : Tb (E u)=0 := LinearMap.mem_ker.mp huH.2
        have mem : x*E u∈prefixErrors P.W c :=
          (Submodule.Quotient.mk_eq_zero _).mp eqT
        have ex := Submodule.disjoint_def.mp detect _ ux mem
        have cell : x (f j)*E u (f j)=0 := congrFun ex (f j)
        change P.x j.val*Function.extend f u 0 (f j)=0 at cell
        rw [f.injective.extend_apply] at cell
        exact jNZ (by simpa only [u,Pi.single_eq_same,mul_one] using cell)
  let L := (Module.finBasis K ((I → K) ⧸ prefixErrors P.W c)).equivFun
  have tight : c-1+2*2≤17+1 := by omega
  obtain ⟨_,_,_,r,U,M,rp,inj,unit,_,pen,transfer,_,_,_⟩ :=
    P.anchored_supported_tight_matrix_transfer_of_live_joint anchor origin units top tri (by decide)
      a₀ ab bp pc tail tight flat₁ flat₂ paid₁ paid₂ live
  let _ : Nonempty (Fin r) := ⟨⟨0,rp⟩⟩
  exact P.anchored_supported_mixed_no_matrix_transfer tri origin top a₀ ab bp pc tail
    L U M inj unit flat₁ flat₂ paid₁ paid₂ wide pen transfer

end RKResearch.Certified.Graded.Chronological
