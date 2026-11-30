module

public import ClockDecoder

@[expose] public section

namespace ERK11ClockDecoder
open Lean.Grind
variable {K : Type} [CommRing K]

/-- Original unscaled incoming rows six and seven, multiplied by twelve.
The sixth has an explicit padded zero in the sixth predecessor slot. -/
def low6 (w : K) : Nat→K
  | 0 => w*(4*w^2-13*w+12)
  | 1 => -9*w^2*(w-2)
  | 2 => 4*w^2*(w-1)
  | 3 => -w^2*(w-3)*(w-1)
  | 4 => w^2*(w-2)*(w-1)
  | _ => 0

def low7 (w : K) : Nat→K
  | 0 => 4*w^3-27*w^2+38*w-12
  | 1 => -9*w*(w^2-6*w+4)
  | 2 => 4*w*(w^2-6*w+2)
  | 3 => -w*(w-1)*(w^2-6*w+6)
  | 4 => w*(w-4)*(w-1)^2
  | 5 => 12
  | _ => 0

theorem low6_sum (w : K) : sum7 (low6 w)=12*w := by
  simp only [sum7,low6]; grind

theorem low7_sum (w : K) : sum7 (low7 w)=12*w := by
  simp only [sum7,low7]; grind

/-- On the actual changed seventh row, dividing by 1+m restores the same
clock w before the global longitudinal scale. This certificate concerns the
row sum; it does not assume equality of higher stage profiles. -/
theorem low7_mixed_clock (w m scale i12 imix : K)
    (h12 : (12:K)*i12=1) (hmix : (1+m)*imix=1) :
    sum7 (fun j => scale*((low7 w j*i12+m*(low6 w j*i12))*imix))=scale*w := by
  have hl : sum7 (fun j => scale*((low7 w j*i12+m*(low6 w j*i12))*imix)) =
    scale*((sum7 (low7 w)*i12+m*(sum7 (low6 w)*i12))*imix) := by
      unfold sum7
      grind
  rw [hl,low6_sum,low7_sum]
  calc
    _ = (scale*w)*((12:K)*i12)*((1+m)*imix) := by grind
    _ = _ := by rw [h12,hmix]; grind

#print axioms low6_sum
#print axioms low7_sum
#print axioms low7_mixed_clock
end ERK11ClockDecoder

