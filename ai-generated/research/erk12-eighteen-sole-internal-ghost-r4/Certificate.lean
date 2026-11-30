module

public import Init

@[expose] public section

namespace ERK12InternalGhostGram

def det3 (a b c d e f g h i : Int) : Int :=
  a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

-- Entries are 60/(i+j+2). The true determinant is 5/60^3 = 1/43200.
theorem exact_scaled : det3 30 20 15 20 15 12 15 12 10 = 5 := by decide

end ERK12InternalGhostGram

