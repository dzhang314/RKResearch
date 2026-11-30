module

public import Init

@[expose] public section

namespace RKCert.DIRK13PairDeflation
variable {R : Type u} [Lean.Grind.CommRing R]

/-- The original first copy has indicator 1, the other r. A polynomial f
on the grouped clocks is physically lifted by subtracting gamma*(f1-f0).
Both independent original columns are retained in the identity. -/
theorem twoPhysicalColumns (a0 ap ae f0 f1 r : R) :
    a0*f0 + ap*f1 + ae*f1 - (ap+r*ae)*(f1-f0) =
    (a0+ap+r*ae)*f0+((1-r)*ae)*f1 := by grind

/-- In particular, the lift of the reduced nonlinear input is literally
0 on the first physical copy and z_e on the second. The two weighted
columns are not incorrectly identified on a nonlinear stage vector. -/
theorem nonlinearColumns (a0 ap ae w y s r ze : R)
    (h : (1-r)*s=ze) :
    (a0+ap+r*ae)*0 + ((1-r)*ae)*(w*y*s) = ae*(w*y*ze) := by grind

/-- Output at the retained copy. The numerator has mass 1-r for the
primitive and nonlinear error z_e, so it reduces to the usual flag. -/
theorem retainedRow (read integral error s z r : R)
    (h : (1-r)*s=z) (hread : read=(1-r)*integral+z*error) :
    read=(1-r)*(integral+s*error) := by grind

/-- At r=1 the pivot becomes genuinely polar. The two homogenized
constraints l=U=0 would force the same regular fourth-site eliminant to
vanish, even if the putative reduced error is infinite. -/
theorem polarCross (u l c cc : R) (h1 : u=0) (h2 : l=0) : c*u-l*cc=0 := by grind

#print axioms twoPhysicalColumns
#print axioms nonlinearColumns
#print axioms retainedRow
#print axioms polarCross
end RKCert.DIRK13PairDeflation
