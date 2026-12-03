module

public import RKCert.ReviewedNative.SDIRK8TwoShortEndTrilinears
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.ShortFace
open GradedPathHeight ShiftedWords ShiftedWords.Mirror Accelerated CubicReads CenteredRead FiveFlag
variable {K : Type*} [Field K] [CharZero K]

theorem trace_reversed (g t u : K) (w : List (Letter K)) :
    trace g t u w=sign w * trace g u t (reverse w) := by
  have sf (x : K) : sign (frontMark g x)= -1:=rfl
  have sd (x : K) : sign (dualMark g x)= -1:=rfl
  have sh : sign (twiceHop g)=1:=rfl
  have rh : reverse (twiceHop g)=twiceHop g:=rfl
  have rd (x : K) : reverse (dualMark g x)=frontMark g x:=by
    change [Letter.hop g,.mark (1-(1-g-x))]=[.hop g,.mark (g+x)]
    rw [show 1-(1-g-x)=g+x by ring]
  have h (a b : List (Letter K)) := model_reverse (a++(w++b))
  unfold trace
  conv_lhs =>
    rw [h (frontMark g t) (dualMark g u),h (twiceHop g) (dualMark g u),
      h (frontMark g t) (twiceHop g),h (twiceHop g) (twiceHop g)]
  simp only [sign_append,reverse_append,sf,sd,sh,rh,rd,reverse_front,List.append_assoc]
  ring

def rawD (g t u : K) := trace g t u [.hop g,.hop g]
def rawM (g t u : K) := trace g t u [.hop g,.hop g,.hop g]
def rawA (long : Bool) (g t u : K) := ((placement long).window g).front g t u
def localFlag (long : Bool) (g t u : K) := directional long g t u (rawD g t u) (rawA long g t u)

theorem flip_d (g t u : K) : rawD g u t=rawD g t u := by
  simpa only [rawD,reverse,sign,one_mul,List.nil_append,List.cons_append] using trace_reversed g u t [.hop g,.hop g]

theorem flip_m (g t u : K) : rawM g u t=rawM g t u := by
  simpa only [rawM,reverse,sign,one_mul,List.nil_append,List.cons_append] using trace_reversed g u t [.hop g,.hop g,.hop g]

theorem flip_a (long : Bool) (g t u : K) :
    rawA (!long) g u t=rawD g t u-((placement long).window g).rear g t u := by
  cases long
  · have h:=trace_reversed g u t [.mark 0,.hop g,.hop g]
    have q:=delete_trace_mark g t u [.hop g,.hop g] [] 1
    change trace g u t [.mark 0,.hop g,.hop g]=trace g t u [.hop g,.hop g]-trace g t u [.hop g,.hop g,.mark 0]
    change _=(-1)*trace g t u [.hop g,.hop g,.mark (1-0)] at h
    change trace g t u [.hop g,.hop g,.mark 1]=trace g t u [.hop g,.hop g,.mark 0]-1*trace g t u [.hop g,.hop g] at q
    rw [sub_zero,q] at h
    rw [h]
    ring
  · have h:=trace_reversed g u t [.hop g,.mark 0,.hop g]
    have q:=delete_trace_mark g t u [.hop g] [.hop g] 1
    change trace g u t [.hop g,.mark 0,.hop g]=trace g t u [.hop g,.hop g]-trace g t u [.hop g,.mark 0,.hop g]
    change _=(-1)*trace g t u [.hop g,.mark (1-0),.hop g] at h
    change trace g t u [.hop g,.mark 1,.hop g]=trace g t u [.hop g,.mark 0,.hop g]-1*trace g t u [.hop g,.hop g] at q
    rw [sub_zero,q] at h
    rw [h]
    ring

theorem local_flags (long : Bool) (g t u : K) (h : Both long g t u) :
    localFlag long g t u=0 ∧ localFlag (!long) g u t=0 := by
  have same : ((placement long).window g).denom g t u=rawD g t u:=by cases long <;> rfl
  unfold localFlag
  rw [flip_a,flip_d g t u,←same]
  exact h

end RKResearch.Certified.Graded.DepthEight.ShortFace
