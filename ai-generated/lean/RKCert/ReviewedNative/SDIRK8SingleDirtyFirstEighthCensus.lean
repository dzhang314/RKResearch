module

public import Init

/-! Seven ordinary clock labels on eight physical rows have no unclassified repeat
after the separately proved chart exclusions. This is only the finite support join. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8SingleDirtyFirstEighthCensus

inductive Early | second | third | fourth | fifth deriving DecidableEq
inductive Middle | sixth | seventh deriving DecidableEq
inductive Rear | ninth | tenth deriving DecidableEq
inductive Slot | early (e : Early) | middle (m : Middle) | rear (r : Rear) deriving DecidableEq

theorem separateSevenInjective {K : Type u} (c : Slot → K)
    (early : ∀ a b : Early, c (.early a) = c (.early b) → a = b)
    (middle : ∀ a b : Middle, c (.middle a) = c (.middle b) → a = b)
    (rear : ∀ a b : Rear, c (.rear a) = c (.rear b) → a = b)
    (matched : ∀ a b, c (.early a) ≠ c (.rear b))
    (terminal : ∀ a b, c (.middle a) ≠ c (.rear b))
    (second : ∀ a, c (.early .second) ≠ c (.middle a))
    (third : ∀ a, c (.early .third) ≠ c (.middle a))
    (fourth : ∀ a, c (.early .fourth) ≠ c (.middle a))
    (fifth : ∀ a, c (.early .fifth) ≠ c (.middle a)) :
    ∀ i j : Slot, c i = c j → i = j
  | .early a, .early b, e => congrArg Slot.early (early a b e)
  | .middle a, .middle b, e => congrArg Slot.middle (middle a b e)
  | .rear a, .rear b, e => congrArg Slot.rear (rear a b e)
  | .early a, .rear b, e => False.elim (matched a b e)
  | .rear b, .early a, e => False.elim (matched a b e.symm)
  | .middle a, .rear b, e => False.elim (terminal a b e)
  | .rear b, .middle a, e => False.elim (terminal a b e.symm)
  | .early .second, .middle a, e => False.elim (second a e)
  | .middle a, .early .second, e => False.elim (second a e.symm)
  | .early .third, .middle a, e => False.elim (third a e)
  | .middle a, .early .third, e => False.elim (third a e.symm)
  | .early .fourth, .middle a, e => False.elim (fourth a e)
  | .middle a, .early .fourth, e => False.elim (fourth a e.symm)
  | .early .fifth, .middle a, e => False.elim (fifth a e)
  | .middle a, .early .fifth, e => False.elim (fifth a e.symm)

end RKCert.Portable.SDIRK8SingleDirtyFirstEighthCensus
end
