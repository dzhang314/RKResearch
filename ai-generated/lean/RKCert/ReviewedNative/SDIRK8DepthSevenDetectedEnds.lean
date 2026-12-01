module

public import Init

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthSevenDetectedEnds

structure Gate where
  p : Nat
  rear : Nat
  weights : List Nat
  ac : List Nat
  obstruction : Nat

def good (w : Gate) : Bool :=
  w.weights.length == 10 && 0 < w.obstruction && w.obstruction < w.p &&
    if w.rear == 0 then w.ac.isEmpty && w.weights.head? == some w.obstruction
    else w.ac.length == 10 && (w.weights.drop 5).all (fun b => 0 < b && b < w.p) &&
      ((20 * ((w.weights.zipWith (fun b x => b*x^2) w.ac).sum) + w.p - 1) % w.p == w.obstruction)

def gates : List Gate := [
  ⟨449, 0, [158,115,324,411,418,0,267,186,266,101], [], 158⟩,
  ⟨449, 59, [12,32,394,203,448,176,436,351,1,193], [424,215,84,300,109,408,48,339,77,318], 184⟩,
  ⟨449, 0, [28,56,433,305,48,0,394,260,150,123], [], 28⟩,
  ⟨449, 130, [176,436,351,1,193,12,32,394,203,448], [424,271,28,438,333,286,317,423,154,106], 3⟩,
  ⟨103, 0, [58,10,102,94,28,0,24,61,99,40], [], 58⟩,
  ⟨103, 24, [27,7,77,82,65,27,7,77,82,65], [52,62,44,1,75,42,40,77,2,35], 20⟩]

theorem detectedDoubleEndsArithmetic : gates.length = 6 ∧ gates.all good = true := by decide

end RKCert.Portable.SDIRK8DepthSevenDetectedEnds

#print axioms RKCert.Portable.SDIRK8DepthSevenDetectedEnds.detectedDoubleEndsArithmetic
