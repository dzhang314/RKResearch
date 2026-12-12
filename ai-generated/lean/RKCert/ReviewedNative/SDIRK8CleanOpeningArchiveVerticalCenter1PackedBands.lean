module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1TensorFactor

@[expose] public section

/-! Split the already checked center-one tensor expression into
small outer-row bands. The final signed identity is reflected with
a single radix, using the separately proved reads and bounds, not
one kernel reduction of the whole nested expression. No numerical
band value, arithmetic fact or generated coefficient is used here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
open RegularClock
open VerticalCenter2Cross (baseOpening)
open IntegerPolyRootReplay IntegerPolyRootReplay.QuadraticAffine IntegerPolyRootReplay.Packing

private theorem tensor_append_read {R : Type*} [CommRing R] (x : R)
    (projection : Base→ℤ) (a b w : Base) (p q : List (List ZP)) :
    Packing.read x (tensorComponent projection a b w (p++q))=
      Packing.read x (tensorComponent projection a b w p)+
        Packing.read x (tensorComponent projection a b (w*b^p.length) q) := by
  induction p generalizing w with
  | nil=>
    simp only [List.nil_append,List.length_nil,pow_zero,mul_one,tensorComponent,
      Packing.read,eval,zero_add]
  | cons row p ih=>
    have e : (w*b)*b^p.length=w*b^(p.length+1) := by
      rw [pow_succ]
      ac_rfl
    simp only [List.cons_append,List.length_cons,tensorComponent,Packing.read,ih (w*b),
      e,add_assoc]

private theorem tensor_append_bound (projection : Base→ℤ) (a b w : Base)
    (p q : List (List ZP)) :
    bound (tensorComponent projection a b w (p++q))=
      bound (tensorComponent projection a b w p)+
        bound (tensorComponent projection a b (w*b^p.length) q) := by
  induction p generalizing w with
  | nil=>
    simp only [List.nil_append,List.length_nil,pow_zero,mul_one,tensorComponent,bound,
      Packing.norm,List.map_nil,List.sum_nil,zero_add]
  | cons row p ih=>
    have e : (w*b)*b^p.length=w*b^(p.length+1) := by
      rw [pow_succ]
      ac_rfl
    simp only [List.cons_append,List.length_cons,tensorComponent,bound,ih (w*b),e,add_assoc]

/-- Exactly 16 bands in the original outer Horner order. The final
single-row band is available as the smallest arithmetic checkpoint. -/
def centerOneBands : List (List (List ZP)) :=
  [[SymmetricSource.q0],[SymmetricSource.q1],[SymmetricSource.q2],[SymmetricSource.q3],
   [SymmetricSource.q4],[SymmetricSource.q5],[SymmetricSource.q6],[SymmetricSource.q7],
   [SymmetricSource.q8],[SymmetricSource.q9],[SymmetricSource.q10],[SymmetricSource.q11],
   [SymmetricSource.q12],[SymmetricSource.q13,SymmetricSource.q14],
   [SymmetricSource.q15,SymmetricSource.q16,SymmetricSource.q17],[SymmetricSource.q18]]

theorem center_one_bands_flatten : centerOneBands.flatten=SymmetricSource.coefficients := rfl

def centerOneBand (projection : Base→ℤ) (k : ℕ) (p : List (List ZP)) : Expr :=
  tensorComponent projection (baseOpening+1) baseOpening ((7:Base)*baseOpening^k) p

def bandsRead {R : Type*} [CommRing R] (x : R) (projection : Base→ℤ) :
    ℕ→List (List (List ZP))→R
  | _, []=>0
  | k, p::ps=>Packing.read x (centerOneBand projection k p)+
      bandsRead x projection (k+p.length) ps

def bandsBound (projection : Base→ℤ) : ℕ→List (List (List ZP))→ℕ
  | _, []=>0
  | k, p::ps=>bound (centerOneBand projection k p)+bandsBound projection (k+p.length) ps

private theorem read_bands {R : Type*} [CommRing R] (x : R) (projection : Base→ℤ)
    (k : ℕ) (ps : List (List (List ZP))) :
    Packing.read x (centerOneBand projection k ps.flatten)=bandsRead x projection k ps := by
  induction ps generalizing k with
  | nil=>rfl
  | cons p ps ih=>
    have w : ((7:Base)*baseOpening^k)*baseOpening^p.length=
        (7:Base)*baseOpening^(k+p.length) := by rw [mul_assoc,←pow_add]
    change Packing.read x (tensorComponent projection (baseOpening+1) baseOpening
      ((7:Base)*baseOpening^k) (p++ps.flatten))=
        Packing.read x (centerOneBand projection k p)+bandsRead x projection (k+p.length) ps
    rw [tensor_append_read,w]
    exact congrArg (fun t=>Packing.read x (centerOneBand projection k p)+t) (ih _)

private theorem bound_bands (projection : Base→ℤ) (k : ℕ) (ps : List (List (List ZP))) :
    bound (centerOneBand projection k ps.flatten)=bandsBound projection k ps := by
  induction ps generalizing k with
  | nil=>rfl
  | cons p ps ih=>
    have w : ((7:Base)*baseOpening^k)*baseOpening^p.length=
        (7:Base)*baseOpening^(k+p.length) := by rw [mul_assoc,←pow_add]
    change bound (tensorComponent projection (baseOpening+1) baseOpening
      ((7:Base)*baseOpening^k) (p++ps.flatten))=
        bound (centerOneBand projection k p)+bandsBound projection (k+p.length) ps
    rw [tensor_append_bound,w]
    exact congrArg (fun t=>bound (centerOneBand projection k p)+t) (ih _)

/-- A witness per band consists of a signed integer read and a natural
upper bound. Both are rechecked in Lean; every band must be present. -/
def BandsFit (B : ℕ) (projection : Base→ℤ) :
    ℕ→List (List (List ZP))→List (ℤ×ℕ)→Prop
  | _, [], []=>True
  | k, p::ps, v::vs=>
    Packing.read (B:ℤ) (centerOneBand projection k p)=v.1 ∧
      bound (centerOneBand projection k p)≤v.2 ∧
      BandsFit B projection (k+p.length) ps vs
  | _, _, _=>False

private theorem fit_sound (B : ℕ) (projection : Base→ℤ) {k : ℕ}
    {ps : List (List (List ZP))} {vs : List (ℤ×ℕ)} (ok : BandsFit B projection k ps vs) :
    bandsRead (B:ℤ) projection k ps=(vs.map Prod.fst).sum ∧
      bandsBound projection k ps≤(vs.map Prod.snd).sum := by
  induction ps generalizing k vs with
  | nil=>
    cases vs with
    | nil=>exact ⟨rfl,le_rfl⟩
    | cons _ _=>exact False.elim ok
  | cons p ps ih=>
    cases vs with
    | nil=>exact False.elim ok
    | cons v vs=>
      rcases ok with ⟨r,b,tail⟩
      obtain ⟨rt,bt⟩:=ih (k:=k+p.length) (vs:=vs) tail
      constructor
      · simp only [bandsRead,List.map_cons,List.sum_cons,r,rt]
      · simpa only [bandsBound,List.map_cons,List.sum_cons] using Nat.add_le_add b bt

/-- The endpoints are the old, unsplit conditional-transfer
expressions. No new trust assumption about a producer or about
the coefficient norm is introduced by splitting the calculation. -/
theorem center_one_check_of_bands (B : ℕ) (projection : Base→ℤ) (rhs : Expr)
    (values : List (ℤ×ℕ)) (ok : BandsFit B projection 0 centerOneBands values)
    (packed : (values.map Prod.fst).sum=Packing.read (B:ℤ) rhs)
    (small : (values.map Prod.snd).sum+bound rhs<B) :
    equalCheck B (centerOneTensorPart projection) rhs=true := by
  obtain ⟨r,b⟩:=fit_sound B projection ok
  have e:=read_bands (B:ℤ) projection 0 centerOneBands
  have n:=bound_bands projection 0 centerOneBands
  have id : centerOneBand projection 0 centerOneBands.flatten=centerOneTensorPart projection := by
    simp only [centerOneBand,center_one_bands_flatten,centerOneTensorPart,pow_zero,mul_one]
  rw [id] at e n
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (e.trans (r.trans packed)),
    decide_eq_true (by rw [n]; exact (Nat.add_le_add_right b _).trans_lt small)⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
