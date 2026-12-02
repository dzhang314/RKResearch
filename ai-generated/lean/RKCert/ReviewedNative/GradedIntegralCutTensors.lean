module

public import RKCert.ReviewedNative.GradedIntegralWordHoles

@[expose] public section

/-! The three kinds of physically calibrated tensor, now over arbitrary
commutative coefficient rings and without division by a clock or pivot. -/
namespace RKResearch.Certified.Graded.IntegralWord
open SmallProjectiveCubicCut
variable {R : Type*} [CommRing R]

def bil (g : R) (a d : ℕ) (p q : Pair R) :=
  v0 g*v2 g a (d-1) p q-v1 g a p*v1 g (d-1) q
def rightTri (g : R) (a c d : ℕ) (p q u : Pair R) :=
  v0 g*v3 g a (c-1) (d-1) p q u-v1 g a p*v2 g (c-1) (d-1) q u
def leftTri (g : R) (a b d : ℕ) (p q u : Pair R) :=
  v0 g*v3 g a b (d-1) p q u-v2 g a b p q*v1 g (d-1) u

structure TwoHom (F : Pair R→Pair R→R) : Prop where
  left : ∀ q,Hom (fun p=>F p q)
  right : ∀ p,Hom (F p)
structure ThreeHom (F : Pair R→Pair R→Pair R→R) : Prop where
  left : ∀ q u,Hom (fun p=>F p q u)
  center : ∀ p u,Hom (fun q=>F p q u)
  right : ∀ p q,Hom (F p q)

theorem bil_hom (g : R) (a d : ℕ) : TwoHom (bil g a d) := by
  constructor
  · intro q p
    simp only [bil]
    have hL := h2l g a (d-1) q p
    have hR := h1 g a p
    dsimp only at hL hR
    rw [hL,hR]
    ring
  · intro p q
    simp only [bil]
    have hL := h2r g a (d-1) p q
    have hR := h1 g (d-1) q
    rw [hL,hR]
    ring

theorem rightTri_hom (g : R) (a c d : ℕ) : ThreeHom (rightTri g a c d) := by
  constructor
  · intro q u p
    simp only [rightTri]
    have hL := h3l g a (c-1) (d-1) q u p
    have hR := h1 g a p
    dsimp only at hL hR
    rw [hL,hR]
    ring
  · intro p u q
    simp only [rightTri]
    have hL := h3m g a (c-1) (d-1) p u q
    have hR := h2l g (c-1) (d-1) u q
    dsimp only at hL hR
    rw [hL,hR]
    ring
  · intro p q u
    simp only [rightTri]
    have hL := h3r g a (c-1) (d-1) p q u
    have hR := h2r g (c-1) (d-1) q u
    rw [hL,hR]
    ring

theorem leftTri_hom (g : R) (a b d : ℕ) : ThreeHom (leftTri g a b d) := by
  constructor
  · intro q u p
    simp only [leftTri]
    have hL := h3l g a b (d-1) q u p
    have hR := h2l g a b q p
    dsimp only at hL hR
    rw [hL,hR]
    ring
  · intro p u q
    simp only [leftTri]
    have hL := h3m g a b (d-1) p u q
    have hR := h2r g a b p q
    dsimp only at hL hR
    rw [hL,hR]
    ring
  · intro p q u
    simp only [leftTri]
    have hL := h3r g a b (d-1) p q u
    have hR := h1 g (d-1) u
    rw [hL,hR]
    ring

def matrixBi (F : Pair R→Pair R→R) : Bi R :=
  ⟨F p0 p0,F p1 p0,F p0 p1,F p1 p1⟩

theorem TwoHom.coefficients {F : Pair R→Pair R→R} (h : TwoHom F) (p q : Pair R) :
    F p q=(matrixBi F).eval p q := by
  have hL := h.left q p
  dsimp only at hL
  rw [hL,h.right p0 q,h.right p1 q]
  unfold matrixBi Bi.eval
  ring

def moveLine (f : Bi R) (p : Line R) : Line R := ⟨f.move p.zero,f.move p.slope⟩

theorem moving_eval (f : Bi R) (p : Line R) (x : R) :
    (moveLine f p).eval x=f.move (p.eval x) := by
  unfold moveLine Line.eval Bi.move
  congr 1 <;> ring

def cubic (F : Pair R→Pair R→Pair R→R) (a b c : Line R) : Cubic R :=
  ⟨F a.zero b.zero c.zero,
    F a.slope b.zero c.zero+F a.zero b.slope c.zero+F a.zero b.zero c.slope,
    F a.slope b.slope c.zero+F a.slope b.zero c.slope+F a.zero b.slope c.slope,
    F a.slope b.slope c.slope⟩

theorem ThreeHom.coefficients {F : Pair R→Pair R→Pair R→R} (h : ThreeHom F) (a b c : Line R) (x : R) :
    F (a.eval x) (b.eval x) (c.eval x)=(cubic F a b c).eval x := by
  have e0 q u := (h.left q u).on_line a x
  have e1 p u := (h.center p u).on_line b x
  have e2 p q := (h.right p q).on_line c x
  simp only [e0,e1,e2,cubic,Cubic.eval]
  ring

theorem ThreeHom.scales {F : Pair R→Pair R→Pair R→R} (h : ThreeHom F) {a b c : Pair R}
    {x y z : R} (pa : a.fits x) (pb : b.fits y) (pc : c.fits z) (zero : F ⟨x,1⟩ ⟨y,1⟩ ⟨z,1⟩=0) :
    F a b c=0 := by
  rw [(h.left b c).scale_of_fits pa,(h.center ⟨x,1⟩ c).scale_of_fits pb,
    (h.right ⟨x,1⟩ ⟨y,1⟩).scale_of_fits pc,zero,mul_zero,mul_zero,mul_zero]

end RKResearch.Certified.Graded.IntegralWord
