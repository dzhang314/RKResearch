module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1DiagonalSplit

@[expose] public section

/-! Combine short diagonal strips without evaluating an unsplit
tensor or storing a second packed integer. Only the displayed
strip reads and bounds and the empty last tail are needed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
open VerticalCenter2Cross (baseOpening)
open IntegerPolyRootReplay IntegerPolyRootReplay.QuadraticAffine IntegerPolyRootReplay.Packing

def emptyDiagonals (t : List (List ZP)) : Bool :=
  t.all (fun p=>p.all List.isEmpty)

private theorem empty_row (x : ℤ) (projection : Base→ℤ) (a w : Base) (p : List ZP)
    (h : p.all List.isEmpty=true) :
    Packing.read x (rowComponent projection a w p)=0 ∧
      bound (rowComponent projection a w p)=0 := by
  induction p generalizing w with
  | nil=>exact ⟨rfl,rfl⟩
  | cons e p ih=>
    change (e.isEmpty && p.all List.isEmpty)=true at h
    obtain ⟨he,hp⟩:=Bool.and_eq_true_iff.mp h
    have z : e=[] := List.isEmpty_iff.mp he
    obtain ⟨r,b⟩:=ih (w*a) hp
    constructor
    · simp only [rowComponent,Packing.read,z,eval,r,mul_zero,add_zero]
    · simp only [rowComponent,bound,z,Packing.norm,List.map_nil,List.sum_nil,b,mul_zero,add_zero]

private theorem empty_tensor (x : ℤ) (projection : Base→ℤ) (a b w : Base) (t : List (List ZP))
    (h : emptyDiagonals t=true) :
    Packing.read x (tensorComponent projection a b w t)=0 ∧
      bound (tensorComponent projection a b w t)=0 := by
  induction t generalizing w with
  | nil=>exact ⟨rfl,rfl⟩
  | cons p t ih=>
    change (p.all List.isEmpty && emptyDiagonals t)=true at h
    obtain ⟨hp,ht⟩:=Bool.and_eq_true_iff.mp h
    obtain ⟨r₀,b₀⟩:=empty_row x projection a w p hp
    obtain ⟨r₁,b₁⟩:=ih (w*b) ht
    constructor
    · simp only [tensorComponent,Packing.read,r₀,r₁,add_zero]
    · simp only [tensorComponent,bound,b₀,b₁,add_zero]

/-- One signed packed integer and one bound per short block.
The shape check at the end forbids dropping any unpaid atoms. -/
def DiagonalStripsFit (B : ℕ) (projection : Base→ℤ) (k d : ℕ) :
    List (ℤ×ℕ)→List (List ZP)→Prop
  | [],t=>emptyDiagonals t=true
  | v::vs,t=>
    Packing.read (B:ℤ) (centerOneBand projection k (mapDiagonalLists (List.take d) t))=v.1 ∧
      bound (centerOneBand projection k (mapDiagonalLists (List.take d) t))≤v.2 ∧
      DiagonalStripsFit B projection k d vs (mapDiagonalLists (List.drop d) t)

/-- The full packed band is defined by exact shifts rather than
repeated as a numeral. Bounds are summed with no radix shifts. -/
def joinDiagonalStrips (B : ℤ) (d : ℕ) : List (ℤ×ℕ)→ℤ×ℕ
  | []=>(0,0)
  | v::vs=>
    let t:=joinDiagonalStrips B d vs
    (v.1+B^d*t.1,v.2+t.2)

theorem diagonal_strips_read_bound (B : ℕ) (projection : Base→ℤ) (k d : ℕ)
    {vs : List (ℤ×ℕ)} {t : List (List ZP)}
    (h : DiagonalStripsFit B projection k d vs t) :
    Packing.read (B:ℤ) (centerOneBand projection k t)=
      (joinDiagonalStrips (B:ℤ) d vs).1 ∧
    bound (centerOneBand projection k t)≤(joinDiagonalStrips (B:ℤ) d vs).2 := by
  induction vs generalizing t with
  | nil=>
    obtain ⟨r,b⟩:=empty_tensor (B:ℤ) projection (baseOpening+1) baseOpening
      ((7:Base)*baseOpening^k) t h
    exact ⟨r,le_of_eq b⟩
  | cons v vs ih=>
    rcases h with ⟨r,b,h⟩
    obtain ⟨rt,bt⟩:=ih (t:=mapDiagonalLists (List.drop d) t) h
    constructor
    · simp only [center_one_band_read_split (B:ℤ) projection k d t,r,rt,joinDiagonalStrips]
    · simpa only [center_one_band_bound_split projection k d t,joinDiagonalStrips]
        using Nat.add_le_add b bt

/-- Prepend one strip-certified band to the exact existing outer
band witness, preserving its correct starting exponent. -/
theorem bands_fit_cons_of_diagonal_strips (B : ℕ) (projection : Base→ℤ) (k d : ℕ)
    {vs : List (ℤ×ℕ)} {t : List (List ZP)} {ps : List (List (List ZP))} {ws : List (ℤ×ℕ)}
    (h : DiagonalStripsFit B projection k d vs t)
    (tail : BandsFit B projection (k+t.length) ps ws) :
    BandsFit B projection k (t::ps) (joinDiagonalStrips (B:ℤ) d vs::ws) := by
  obtain ⟨r,b⟩:=diagonal_strips_read_bound B projection k d h
  exact ⟨r,b,tail⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
