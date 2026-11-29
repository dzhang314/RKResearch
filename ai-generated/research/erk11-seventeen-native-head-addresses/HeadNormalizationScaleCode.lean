import HighLeakCode

namespace ERKPhysical.ClockMesh
open FinalQuadratic Leak

theorem normalizedCoefficientCode :
    unscaledIDs.map (fun j=>arRef.mul (some j) (some leakScale))=gIds.map some := by decide +kernel

#print axioms normalizedCoefficientCode
end ERKPhysical.ClockMesh
