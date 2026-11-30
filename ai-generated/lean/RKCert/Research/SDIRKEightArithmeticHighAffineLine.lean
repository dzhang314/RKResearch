module

/-! Core-only linearity and zero-guard gates for the actual affine h minor. -/@[expose] public section
namespace RKCert.Research.SDIRKEightArithmeticHighAffineLine

universe w v

theorem span_vanishes {R : Type w} [Lean.Grind.CommRing R] {V : Type v}
    [Zero V] [Add V] [SMul R V] (D : V → R)
    (zeroD : D 0 = 0) (addD : ∀ x y, D (x+y)=D x+D y)
    (mulD : ∀ a x, D (a • x)=a*D x)
    (xs : List (R × V)) (vanish : ∀ z ∈ xs, D z.2=0) :
    D (xs.foldr (fun z s => z.1 • z.2+s) 0)=0 := by
  induction xs with
  | nil => simpa using zeroD
  | cons a xs ih =>
    have h0 : D a.2=0 := vanish a (by simp)
    have tail : ∀ z ∈ xs, D z.2=0 := by intro z hz; exact vanish z (by simp [hz])
    change D (a.1 • a.2 + List.foldr (fun z s => z.1 • z.2 + s) 0 xs)=0
    rw [addD,mulD,h0,ih tail]
    grind

theorem affine_minor_gate {R : Type w} [Lean.Grind.CommRing R] {V : Type v}
    [Add V] [SMul R V] (D : V → R)
    (addD : ∀ x y, D (x+y)=D x+D y) (mulD : ∀ a x, D (a • x)=a*D x)
    (h : R) (row0 row1 : V) (hw : D (row0+h • row1)=0) :
    D row0+h*D row1=0 := by
  simpa only [addD,mulD] using hw

theorem derivative_factor_guard {R : Type w} [Lean.Grind.CommRing R]
    (w w' f f' d' : R)
    (noZero : ∀ x y : R, x*y=0 → x=0 ∨ y=0)
    (hw : w=0) (hf : f ≠ 0) (hd : d'=f*w'+f'*w) (hz : d'=0) :
    w'=0 := by
  have h0 : f*w'=0 := by grind
  exact (noZero _ _ h0).resolve_left hf

end RKCert.Research.SDIRKEightArithmeticHighAffineLine

#print axioms RKCert.Research.SDIRKEightArithmeticHighAffineLine.span_vanishes
#print axioms RKCert.Research.SDIRKEightArithmeticHighAffineLine.affine_minor_gate
#print axioms RKCert.Research.SDIRKEightArithmeticHighAffineLine.derivative_factor_guard
