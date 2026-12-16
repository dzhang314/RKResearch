module

public import RKCert.ReviewedNative.Chronological.AnchoredPrecedingInvisibleLine
public import RKCert.ReviewedNative.Chronological.AnchoredPrecedingShortening
public import RKCert.ReviewedNative.Chronological.AnchoredQuotientColumns

public section

/-! # The shortened actual preceding column block -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Reverse

/-- The actual one-extra-row allocation canonically shortens by the
primitive-invisible error line. Its induced primitive has image
equal to its kernel of dimension g−1, and commutes with the induced
clock. The two maps are induced from the literal physical matrix and
clock on the same quotient, not abstract rank witnesses. -/
theorem ResidualBand.first_deficient_preceding_shortened_of_more_errors
    {K : Type*} [Field K] {d g : ℕ}
    (P : ResidualBand K d g) (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1) (a b : ℕ) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    let e := rowEnd T Y
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T 0 (e (g-1)+1) (e g) < g →
    finrank K (prefixErrors P.W a)<finrank K (prefixErrors P.W b) →
    let J := {i : Fin (d+1) // a ≤ i.val ∧ i.val < b}
    let ρ : (Fin (d+1) → K) →ₗ[K] (J → K) := LinearMap.funLeft K K Subtype.val
    let y : J → K := fun j => P.x j.val
    let X := LinearMap.mulLeft K y
    let M : Matrix J J K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    ∃ w∈P.W, w∈annih (rowGraph T 0 b) ∧ (∀ i, i.val<a → w i=0) ∧ ρ w≠0 ∧
      let V := K ∙ ρ w
      ∃ Db Xb : ((J → K) ⧸ V) →ₗ[K] ((J → K) ⧸ V),
        (∀ z, Db (V.mkQ z)=V.mkQ (M.mulVecLin z)) ∧
        (∀ z, Xb (V.mkQ z)=V.mkQ (X z)) ∧
        Db.ker=LinearMap.range Db ∧ finrank K Db.ker=g-1 ∧
        ∀ z, Db (Xb z)=Xb (Db z) := by
  intro T C Y e ha hb short more J ρ y X M
  obtain ⟨w,hw,invisible,head,nonzero⟩ :=
    P.first_deficient_preceding_supported_invisible origin top tri large near a b ha hb short more
  have rowData := P.first_deficient_preceding_shortening_rows
    origin top tri large near a b w ha hb short more hw invisible head nonzero
  obtain ⟨clock,full,size,dim,commute⟩ := rowData
  exact ⟨w,hw,invisible,head,nonzero,
    quotient_columns_of_annihilator_full M y (K ∙ ρ w) (g-1) clock full size dim commute⟩

end RKResearch.Certified.Graded.Chronological
