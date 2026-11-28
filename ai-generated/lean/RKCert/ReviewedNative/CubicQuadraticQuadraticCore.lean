module

public import Init

@[expose] public section

/-! Integer operations for a monic cubic–quadratic–quadratic tower. -/
namespace RKResearch.Certified.CubicQuadraticQuadraticReplay

universe u

abbrev Q2 (T : Type u) := T × T
abbrev Q3 (T : Type u) := T × T × T
abbrev C3 := Q3 Int

def c2 {T : Type u} (pk : Int → T) (i : Int) : Q2 T := (pk i, pk 0)
def c3 {T : Type u} (pk : Int → T) (i : Int) : Q3 T := (pk i, pk 0, pk 0)
def a2 {T : Type u} (add : T → T → T) (p q : Q2 T) : Q2 T :=
  (add p.1 q.1, add p.2 q.2)
def a3 {T : Type u} (add : T → T → T) (p q : Q3 T) : Q3 T :=
  (add p.1 q.1, add p.2.1 q.2.1, add p.2.2 q.2.2)

/-- Remainder of a product under x² = r₀+r₁x. -/
def m2 {T : Type u} (add mul : T → T → T) (r p q : Q2 T) : Q2 T :=
  let h := mul p.2 q.2
  (add (mul p.1 q.1) (mul r.1 h),
   add (add (mul p.1 q.2) (mul p.2 q.1)) (mul r.2 h))

/-- Remainder of a product under x³ = r₀+r₁x+r₂x².
The degree-four contribution is reduced before the degree-three one. -/
def m3 {T : Type u} (add mul : T → T → T) (r p q : Q3 T) : Q3 T :=
  let h4 := mul p.2.2 q.2.2
  let h3 := add (add (mul p.2.1 q.2.2) (mul p.2.2 q.2.1)) (mul r.2.2 h4)
  (add (mul p.1 q.1) (mul r.1 h3),
   add (add (mul p.1 q.2.1) (mul p.2.1 q.1))
     (add (mul r.1 h4) (mul r.2.1 h3)),
   add (add (add (mul p.1 q.2.2) (mul p.2.1 q.2.1)) (mul p.2.2 q.1))
     (add (mul r.2.1 h4) (mul r.2.2 h3)))


def pack3 := c3 (fun i => i)
def add3 : C3 → C3 → C3 := a3 Int.add

abbrev C6 := Q2 C3
abbrev C12 := Q2 C6
structure Reductions where
  inner : C3
  middle : C6
  outer : C12

def pack6 : Int → C6 := c2 pack3
def pack : Int → C12 := c2 pack6
def add6 : C6 → C6 → C6 := a2 add3
def add : C12 → C12 → C12 := a2 add6
def mul3 (D : Reductions) : C3 → C3 → C3 :=
  m3 Int.add Int.mul D.inner

def mul6 (D : Reductions) : C6 → C6 → C6 :=
  m2 add3 (mul3 D) D.middle

def mul (D : Reductions) : C12 → C12 → C12 :=
  m2 add6 (mul6 D) D.outer

def sc3 (k : Int) (u : C3) : C3 := (k*u.1,k*u.2.1,k*u.2.2)
def sc6 (k : Int) (u : C6) : C6 := (sc3 k u.1,sc3 k u.2)
def sc (k : Int) (u : C12) : C12 := (sc6 k u.1,sc6 k u.2)

def smul (D : Reductions) (u v : C12) : C12 :=
  if u.2 = pack6 0 ∧ u.1.2 = pack3 0 ∧ u.1.1.2 = (0,0)
  then sc u.1.1.1 v
  else if v.2 = pack6 0 ∧ v.1.2 = pack3 0 ∧ v.1.1.2 = (0,0)
  then sc v.1.1.1 u
  else mul D u v

end RKResearch.Certified.CubicQuadraticQuadraticReplay
