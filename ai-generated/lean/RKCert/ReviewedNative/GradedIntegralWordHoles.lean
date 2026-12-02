module

public import RKCert.ReviewedNative.GradedIntegralWord

@[expose] public section

/-! Homogeneous mark linearity at any one physical slot. The two basis
marks are the clock and the negative identity. Arbitrary prefixes and
suffixes are retained, so shared numerical shifts on incomparable slots
do not affect the expansion. -/
namespace RKResearch.Certified.Graded.IntegralWord
open SmallProjectiveCubicCut
variable {R : Type*} [CommRing R]

def p0 : Pair R := ⟨0,1⟩
def p1 : Pair R := ⟨1,0⟩

def Hom (F : Pair R→R) := ∀ p,F p=p.z*F p0+p.x*F p1

theorem mark_hom (g : R) (past future : List (Option (Pair R))) (j : ℕ) :
    Hom (fun p=>flow g (past++some p::future) j) := by
  intro p
  induction past generalizing j with
  | nil =>
    simp only [List.nil_append,flow,p0,p1,mul_one,mul_zero,zero_mul,one_mul,sub_zero]
    ring
  | cons op past ih =>
    cases op with
    | none =>
      simp only [List.cons_append,flow,ih]
      ring
    | some q =>
      simp only [List.cons_append,flow,ih]
      ring

theorem frame_hom (g : R) (past : List (Option (Pair R)))
    {word : Pair R→List (Option (Pair R))} (h : ∀ j,Hom (fun p=>flow g (word p) j)) (j : ℕ) :
    Hom (fun p=>flow g (past++word p) j) := by
  intro p
  induction past generalizing j with
  | nil => exact h j p
  | cons op past ih =>
    cases op with
    | none =>
      simp only [List.cons_append,flow,ih]
      ring
    | some q =>
      simp only [List.cons_append,flow,ih]
      ring

def hops (n : ℕ) : List (Option (Pair R)) := List.replicate n none

def v0 (g : R) := flow g (hops 7) 0
def v1 (g : R) (a : ℕ) (p : Pair R) := flow g (hops a++some p::hops (6-a)) 0
def v2 (g : R) (a b : ℕ) (p q : Pair R) :=
  flow g (hops a++some p::(hops (b-a-1)++some q::hops (6-b))) 0
def v3 (g : R) (a b c : ℕ) (p q u : Pair R) :=
  flow g (hops a++some p::(hops (b-a-1)++some q::(hops (c-b-1)++some u::hops (6-c)))) 0

theorem h1 (g : R) (a : ℕ) : Hom (v1 g a) := mark_hom g _ _ _

theorem h2l (g : R) (a b : ℕ) (q : Pair R) : Hom (fun p=>v2 g a b p q) :=
  mark_hom g _ _ _

theorem h2r (g : R) (a b : ℕ) (p : Pair R) : Hom (v2 g a b p) := by
  exact frame_hom g (hops a) (fun j=>frame_hom g [some p]
    (fun i=>mark_hom g (hops (b-a-1)) (hops (6-b)) i) j) 0

theorem h3l (g : R) (a b c : ℕ) (q u : Pair R) : Hom (fun p=>v3 g a b c p q u) :=
  mark_hom g _ _ _

theorem h3m (g : R) (a b c : ℕ) (p u : Pair R) : Hom (fun q=>v3 g a b c p q u) := by
  exact frame_hom g (hops a) (fun j=>frame_hom g [some p]
    (fun i=>mark_hom g (hops (b-a-1)) (hops (c-b-1)++some u::hops (6-c)) i) j) 0

theorem h3r (g : R) (a b c : ℕ) (p q : Pair R) : Hom (v3 g a b c p q) := by
  exact frame_hom g (hops a) (fun j=>frame_hom g [some p] (fun i=>
    frame_hom g (hops (b-a-1)) (fun n=>frame_hom g [some q]
      (fun m=>mark_hom g (hops (c-b-1)) (hops (6-c)) m) n) i) j) 0

theorem Hom.diffScaled {F G : Pair R→R} (f : Hom F) (g : Hom G) (a b : R) :
    Hom (fun p=>a*F p-G p*b) := by
  intro p
  change a*F p-G p*b=p.z*(a*F p0-G p0*b)+p.x*(a*F p1-G p1*b)
  rw [f p,g p]
  ring

theorem Hom.scale_of_fits {F : Pair R→R} (h : Hom F) {p : Pair R} {x : R} (hx : p.fits x) :
    F p=p.z*F ⟨x,1⟩ := by
  rw [h p,h ⟨x,1⟩,show p.x=p.z*x from hx]
  dsimp
  ring

structure Line (R : Type*) where
  zero : Pair R
  slope : Pair R

def Line.eval (p : Line R) (x : R) : Pair R :=
  ⟨p.zero.x+x*p.slope.x,p.zero.z+x*p.slope.z⟩

theorem Hom.on_line {F : Pair R→R} (h : Hom F) (p : Line R) (x : R) :
    F (p.eval x)=F p.zero+x*F p.slope := by
  rw [h (p.eval x),h p.zero,h p.slope]
  unfold Line.eval
  ring

end RKResearch.Certified.Graded.IntegralWord
