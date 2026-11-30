module

public import SquarePhysicalAdapter
public import HighClockTaps

@[expose] public section

namespace ERKPhysical.FinalQuadratic
open scoped Matrix

/-- The two repeated physical clock premises of the previous real square
adapter are discharged on the literal tableau, not assumed to be equal
because the nominal nodes were. -/
theorem native_square_after_clock_binding
    (hterminal : (A *ᵥ 1) 16=1)
    (hmean : ∑ i : Fin 17,b i*baseH i=v 137)
    (hbase : ∑ i : Fin 17,b i*(baseH i)^2=v 1103)
    (huCard : (b 12+b 13)*(v 1209*(v 3-v 7))=v 1252)
    (heCard : b 16*(v 1217*(1-v 7))=v 1287) :
    b ⬝ᵥ (fun i : Fin 17=>endH i*endH i)=0 :=
  native_square_of_poly_bindings ClockMesh.repeatedU ClockMesh.repeatedV
    hterminal hmean hbase huCard heCard

#print axioms native_square_after_clock_binding
end ERKPhysical.FinalQuadratic

