module

public import RKCert.ReviewedNative.SDIRK8RegularBilinearRows
public import RKCert.ReviewedNative.SDIRK8NineMiddleWordPencil

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock
open ShiftedWords DepthEight.Accelerated MiddleWords GradedPathHeight.MiddlePencil
variable {K : Type*} [Field K]

private theorem model_mark (l r : List (Letter K)) (x : K) (n : ℕ) :
    model (l++ .mark x::r) n=model (l++ .mark 0::r) n-x*model (l++r) n := by
  induction l generalizing n with
  | nil => simp only [List.nil_append,model,zero_mul,sub_zero]
  | cons c l ih =>
    cases c <;> simp only [List.cons_append,model] <;> rw [ih (n+1),ih n] <;> ring

theorem trace_mark (g t u : K) (l r : List (Letter K)) (x : K) :
    trace g t u (l++ .mark x::r)=trace g t u (l++ .mark 0::r)-x*trace g t u (l++r) := by
  have h (p q : List (Letter K)) :
      model (p++((l++ .mark x::r)++q)) 1=
        model (p++((l++ .mark 0::r)++q)) 1-x*model (p++((l++r)++q)) 1:=by
    simpa only [List.append_assoc,List.cons_append] using model_mark (p++l) (r++q) x 1
  unfold trace
  rw [h (frontMark g t) (dualMark g u),h (twiceHop g) (dualMark g u),
    h (frontMark g t) (twiceHop g),h (twiceHop g) (twiceHop g)]
  ring

private theorem first (g t u x : K) (r : List (Letter K)) :
    trace g t u (.mark x::r)=trace g t u (.mark 0::r)-x*trace g t u r:=
  trace_mark g t u [] r x

private theorem last (g t u y : K) (l : List (Letter K)) :
    trace g t u (l++[.mark y])=trace g t u (l++[.mark 0])-y*trace g t u l:=by
  simpa only [List.append_nil] using trace_mark g t u l [] y

def slot (g : K) : Fin 3→List (Letter K)
  | 0=>[.hop g]
  | 1=>[.mark 0]
  | _=>[]

def rawCells (g t u : K) (w : List (Letter K)) : NineCells K :=
  fun i j=>trace g t u (slot g j++(w++slot g i))

private theorem slot_zero (g : K) : slot g 0=[.hop g] := rfl
private theorem slot_one (g : K) : slot g 1=[.mark 0] := rfl
private theorem slot_two (g : K) : slot g 2=[] := rfl

attribute [local irreducible] trace

private theorem entry00 (g t u a y : K) (w : List (Letter K)) :
    shifted (rawCells g t u w) a y false false=trace g t u (.hop g::(w++[.hop g])) := by
  simp only [shifted,rawCells,slot_zero,List.cons_append,List.nil_append]

private theorem entry01 (g t u a y : K) (w : List (Letter K)) :
    shifted (rawCells g t u w) a y false true=trace g t u (.mark a::(w++[.hop g])) := by
  simp only [shifted,rawCells,slot_zero,slot_one,slot_two,List.cons_append,List.nil_append]
  exact (first g t u a (w++[.hop g])).symm

private theorem entry10 (g t u a y : K) (w : List (Letter K)) :
    shifted (rawCells g t u w) a y true false=trace g t u (.hop g::(w++[.mark y])) := by
  simp only [shifted,rawCells,slot_zero,slot_one,slot_two,List.cons_append,List.nil_append,List.append_nil]
  exact (last g t u y (.hop g::w)).symm

private theorem entry11 (g t u a y : K) (w : List (Letter K)) :
    shifted (rawCells g t u w) a y true true=trace g t u (.mark a::(w++[.mark y])) := by
  simp only [shifted,rawCells,slot_one,slot_two,List.cons_append,List.nil_append,List.append_nil]
  have f : trace g t u (.mark a::(w++[.mark y]))=
      trace g t u (.mark 0::(w++[.mark y]))-a*trace g t u (w++[.mark y]):=
    first g t u a (w++[Letter.mark y])
  have c : trace g t u (.mark 0::(w++[.mark y]))=
      trace g t u (.mark 0::(w++[.mark 0]))-y*trace g t u (.mark 0::w):=
    last g t u y (.mark 0::w)
  have z : trace g t u (w++[.mark y])=trace g t u (w++[.mark 0])-y*trace g t u w:=
    last g t u y w
  linear_combination -f-c+a*z

theorem shifted_words (g t u a y : K) (w : List (Letter K)) :
    shifted (rawCells g t u w) a y=
      fun i j=>trace g t u (letter g a j :: (w++[letter g y i])) := by
  funext i j
  cases i <;> cases j
  · exact entry00 g t u a y w
  · exact entry01 g t u a y w
  · exact entry10 g t u a y w
  · exact entry11 g t u a y w

theorem reflected_words (g t u a d : K) (w : List (Letter K)) :
    shifted (reflected (rawCells g t u w)) a d=
      signRow (fun i j=>trace g t u (letter g a j :: (w++[letter g (1-d) i]))) := by
  rw [reflect_shifted,shifted_words]

end RKResearch.Certified.Graded.DepthNine.RegularClock
