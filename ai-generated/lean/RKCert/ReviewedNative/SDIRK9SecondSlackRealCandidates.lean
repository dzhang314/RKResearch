module

public import Init

/-! Finite exact interval sign and split cubic receipts for the ordinary second-slack candidate cap. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9SecondSlackRealCandidates
set_option maxRecDepth 2500
structure Ival where
  lo : Int
  hi : Int
def ic (a : Int) : Ival := ⟨a,a⟩
def addI (a b : Ival) : Ival := ⟨a.lo+b.lo,a.hi+b.hi⟩
def mulI (a b : Ival) : Ival :=
  let t := a.lo*b.lo; let u := a.lo*b.hi; let v := a.hi*b.lo; let w := a.hi*b.hi
  ⟨min (min t u) (min v w),max (max t u) (max v w)⟩
def powerI (a : Ival) : Nat → Ival
  | 0 => ic 1
  | n+1 => mulI (powerI a n) a
def terms (cs : List (Int × Nat × Nat)) (q z : Ival) : Ival :=
  cs.foldl (fun s t => addI s (mulI (ic (t.1*(2^(72*(4-t.2.1-t.2.2)) : Int)))
    (mulI (powerI q t.2.1) (powerI z t.2.2)))) (ic 0)
def aTerms : List (Int × Nat × Nat) := [(4,2,1),(-16,2,0),(2,1,2),(-20,1,1),(48,1,0),(-4,0,2),(24,0,1),(-16,0,0)]
def bTerms : List (Int × Nat × Nat) := [(20,2,1),(-16,2,0),(10,1,2),(-68,1,1),(48,1,0),(-4,0,2),(24,0,1),(-32,0,0)]
def signOK (q z : Int) (keep : Bool) : Bool :=
  let Q : Ival := ⟨q,q+1⟩; let Z : Ival := ⟨z,z+1⟩
  let a := terms aTerms Q Z; let b := terms bTerms Q Z; let u := mulI a (addI a b)
  if keep then decide (0 < u.lo) else decide (u.hi < 0)
def hor (cs : List Nat) (x p : Nat) : Nat := cs.foldr (fun h y => (h+x*y)%p) 0
theorem box0 : signOK (645112066449031824340 : Int) (-119663084428141705409384 : Int) true = true := by decide
theorem box1 : signOK (10287834274473210355285 : Int) (-25663052462663917685171 : Int) true = true := by decide
theorem box2 : signOK (-414918463116649185892 : Int) (-14746120602870901835818 : Int) true = true := by decide
theorem box3 : signOK (-1073067671572451002948 : Int) (-8657662530574288497592 : Int) true = true := by decide
theorem box4 : signOK (15237022575174258364077 : Int) (-7475097997216921105620 : Int) true = true := by decide
theorem box5 : signOK (6793498687375059089865 : Int) (-7349907906471272866812 : Int) true = true := by decide
theorem box6 : signOK (2146614492964276286269 : Int) (-4264838379493466435154 : Int) true = true := by decide
theorem box7 : signOK (4156835901210425978568 : Int) (-1862187185184376340007 : Int) true = true := by decide
theorem box8 : signOK (15237022575174258364077 : Int) (4019940690009398281332 : Int) true = true := by decide
theorem box9 : signOK (-1073067671572451002948 : Int) (5450453377396225047537 : Int) true = true := by decide
theorem box10 : signOK (2146614492964276286269 : Int) (7635600436822431360769 : Int) true = true := by decide
theorem box11 : signOK (4156835901210425978568 : Int) (9996806474003405005729 : Int) true = true := by decide
theorem box12 : signOK (6793498687375059089865 : Int) (11949745272782653517334 : Int) true = true := by decide
theorem box13 : signOK (10287834274473210355285 : Int) (13504291012004634006663 : Int) true = true := by decide
theorem box14 : signOK (-1073067671572451002948 : Int) (21158458621230563062134 : Int) true = true := by decide
theorem box15 : signOK (4156835901210425978568 : Int) (26195898777315735597158 : Int) false = true := by decide
theorem box16 : signOK (2146614492964276286269 : Int) (28750623608394981392776 : Int) true = true := by decide
theorem box17 : signOK (6793498687375059089865 : Int) (48269804614376328566201 : Int) false = true := by decide
theorem box18 : signOK (15237022575174258364077 : Int) (52148044631920714892614 : Int) true = true := by decide
theorem box19 : signOK (10287834274473210355285 : Int) (597792361750000988379803 : Int) true = true := by decide
theorem roots1039 : ([21, 451, 477] : List Nat).all (fun z => hor [944, 840, 90, 1] z 1039 == 0) = true := by decide
theorem roots1163 : ([493, 561, 1157] : List Nat).all (fun z => hor [1000, 433, 115, 1] z 1163 == 0) = true := by decide
end RKCert.Portable.SDIRK9SecondSlackRealCandidates
end
