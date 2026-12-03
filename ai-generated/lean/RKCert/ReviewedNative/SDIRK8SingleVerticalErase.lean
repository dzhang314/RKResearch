module

public import RKCert.ReviewedNative.SDIRK8SingleVerticalPhysicalPencils
public import RKCert.ReviewedNative.GradedCenteredReadInsertion

@[expose] public section

/-! Only the regular end contains an unknown fourth clock. Erasing
its centered mark subtracts the corresponding original shorter word.
The opposite end can be seeded by either the actual row or the head. -/
namespace RKResearch.Certified.Graded.DepthNine.Hybrid
open ShiftedWords VerticalNodes DepthEight.Accelerated DepthEight.CenteredRead GradedPathHeight.MiddlePencil
variable {K : Type*} [Field K]

private theorem erase_signed (g u : K) (pre suff : List (Letter K)) (z : K) :
    signedOnly g u (pre++(.mark z::suff))=signedOnly g u (pre++(.mark 0::suff))-z*signedOnly g u (pre++suff) := by
  have cut (h : List (Letter K)) :
      model ((pre++(.mark z::suff))++h) 1=model ((pre++(.mark 0::suff))++h) 1-
        z*model ((pre++suff)++h) 1 := by
    simpa only [List.append_assoc,List.cons_append] using delete_mark pre (suff++h) z 1
  unfold signedOnly
  rw [cut,cut]
  ring

private theorem erase_one (g t : K) (pre suff : List (Letter K)) (z : K) :
    oneRead g t (pre++(.mark z::suff))=oneRead g t (pre++(.mark 0::suff))-z*oneRead g t (pre++suff) := by
  have cut (h : List (Letter K)) :
      model (h++(pre++(.mark z::suff))) 1=model (h++(pre++(.mark 0::suff))) 1-
        z*model (h++(pre++suff)) 1 := by
    simpa only [List.append_assoc] using delete_mark (h++pre) suff z 1
  unfold oneRead
  rw [cut,cut]
  ring

theorem erase_regular_input (g t u z : K) (w : List (Letter K)) (r : Leg K) :
    value g t u w (.head [.mark z]) r=
      value g t u w (.head [.mark 0]) r-z*value g t u w (.head []) r := by
  cases r with
  | seed d=>exact erase_one g t [] (w++d) z
  | head d=>exact delete_trace_mark g t u [] (w++d) z

theorem erase_regular_output (g t u z : K) (w : List (Letter K)) (e : Leg K) :
    value g t u w e (.head [.mark z])=
      value g t u w e (.head [.mark 0])-z*value g t u w e (.head []) := by
  cases e with
  | seed a=>
    simpa only [value,List.append_assoc,List.append_nil] using erase_signed g u (a++w) [] z
  | head a=>
    simpa only [value,List.append_assoc,List.append_nil] using delete_trace_mark g t u (a++w) [] z

/-- Place the other (regular) end in row position. Transposition is
only a convenient indexing convention on the three physical pencils. -/
def orientedTable (front : Bool) (g t u c : K) (w : List (Letter K)) : Two K :=
  match front with
  | true=>table g t u (frontVertical g t) (regular g c) w
  | false=>fun i j=>table g t u (regular g c) (rearVertical g u) w j i

def missingMark (front : Bool) (g t u : K) (w : List (Letter K)) (j : Bool) :=
  match front with
  | true=>value g t u w (frontVertical g t j) (.head [])
  | false=>value g t u w (.head []) (rearVertical g u j)

theorem oriented_const (front : Bool) (g t u c : K) (w : List (Letter K)) (j : Bool) :
    orientedTable front g t u c w false j=orientedTable front g t u 0 w false j := by cases front <;> rfl

theorem oriented_affine (front : Bool) (g t u c : K) (w : List (Letter K)) (j : Bool) :
    orientedTable front g t u c w true j=orientedTable front g t u 0 w true j-c*missingMark front g t u w j := by
  cases front with
  | true=>exact erase_regular_output g t u c w (frontVertical g t j)
  | false=>exact erase_regular_input g t u c w (rearVertical g u j)

end RKResearch.Certified.Graded.DepthNine.Hybrid
