module

public import Init

/-! Finite-moment argument for frozen-prefix extensions.  The row pairs below
are (clock, signed amplitude); they need not be distinct or positive. -/

@[expose] public section
namespace RKCert.ReviewedNative.FrozenMidpointExtension
variable {R : Type u} [Lean.Grind.CommRing R]

def evalSum (xs : List (R × R)) (f : R → R) : R :=
  match xs with
  | [] => 0
  | (x,w)::xs => w*f x + evalSum xs f

def nodal (rs : List R) (x : R) : R :=
  match rs with
  | [] => 1
  | a::rs => (x-a)*nodal rs x

theorem nodal_of_mem {x : R} {rs : List R} (hx : x ∈ rs) : nodal rs x = 0 := by
  induction rs with
  | nil => simp at hx
  | cons a rs ih =>
    rcases List.mem_cons.mp hx with h | h
    · rw [h]; simp [nodal]; grind
    · rw [nodal,ih h]; grind

def shiftRows (xs : List (R × R)) (a : R) : List (R × R) :=
  xs.map fun v => (v.1,v.2*(v.1-a))

theorem shiftPoly (xs : List (R × R)) (a : R) (f : R → R) :
    evalSum (shiftRows xs a) f = evalSum xs (fun x => (x-a)*f x) := by
  induction xs with
  | nil => rfl
  | cons hd xs ih =>
    rcases hd with ⟨x,w⟩
    simp only [shiftRows,List.map_cons,evalSum] at *
    rw [ih]; grind

theorem shiftMoment (xs : List (R × R)) (a : R) (n : Nat) :
    evalSum (shiftRows xs a) (fun x => x^n) =
    evalSum xs (fun x => x^(n+1)) - a*evalSum xs (fun x => x^n) := by
  induction xs with
  | nil => simp [evalSum,shiftRows]; grind
  | cons hd xs ih =>
    rcases hd with ⟨x,w⟩
    simp only [shiftRows,List.map_cons,evalSum] at *
    rw [ih]; grind

/-- If sufficient monomial moments vanish, their linear combination
with the product of any listed roots vanishes, even in small characteristic. -/
theorem annihilatesNodal (rs : List R) (xs : List (R × R))
    (h : ∀ n, n ≤ rs.length → evalSum xs (fun x => x^n) = 0) :
    evalSum xs (nodal rs) = 0 := by
  induction rs generalizing xs with
  | nil =>
    have hh := h 0 (by simp)
    have e : (fun x : R => x^0) = (fun _ => (1:R)) := by funext x; grind
    rw [e] at hh
    exact hh
  | cons a rs ih =>
    change evalSum xs (fun x => (x-a)*nodal rs x) = 0
    rw [← shiftPoly]
    apply ih
    intro n hn
    rw [shiftMoment,h (n+1) (by simp; omega),h n (by simp; omega)]
    grind

theorem evalZero (xs : List (R × R)) (f : R → R)
    (h : ∀ v ∈ xs, v.2*f v.1 = 0) : evalSum xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    rcases v with ⟨x,w⟩
    have hh := h (x,w) (by simp)
    have ht := ih (fun u hu => h u (by simp [hu]))
    change w*f x + evalSum xs f = 0
    rw [ht]; change w*f x=0 at hh; grind

/-- One ghost's weight survives only at a possible new clock.  Other
signed amplitudes are arbitrary, and do not need to be nonzero. -/
theorem isolateGhost (g a b t u wg hg c1 c2 c3 c4 c5 : R) (d : R)
    (invFactor : R) (unitH : invFactor * (hg*(g-a)*(g-b)*(g-d)) = 1)
    (hm : ∀ n, n ≤ 5 →
      evalSum [(g,wg*hg),(a,c1),(b,c2),(d,c3),(t,c4),(u,c5)]
        (fun x => x^n) = 0) :
    wg*(g-t)*(g-u) = 0 := by
  let rs := [a,b,d,t,u]
  have z := annihilatesNodal rs [(g,wg*hg),(a,c1),(b,c2),(d,c3),(t,c4),(u,c5)] hm
  have za : nodal rs a=0 := nodal_of_mem (by simp [rs])
  have zb : nodal rs b=0 := nodal_of_mem (by simp [rs])
  have zd : nodal rs d=0 := nodal_of_mem (by simp [rs])
  have zt : nodal rs t=0 := nodal_of_mem (by simp [rs])
  have zu : nodal rs u=0 := nodal_of_mem (by simp [rs])
  simp only [evalSum,za,zb,zd,zt,zu] at z
  have hz : (wg*hg)*((g-a)*((g-b)*((g-d)*((g-t)*((g-u)*1)))))=0 := by
    change (wg*hg)*nodal [a,b,d,t,u] g=0
    grind
  calc
    wg*(g-t)*(g-u) = (invFactor * (hg*(g-a)*(g-b)*(g-d))) *
      (wg*(g-t)*(g-u)) := by rw [unitH]; grind
    _ = invFactor *((wg*hg)*((g-a)*((g-b)*((g-d)*((g-t)*((g-u)*1)))))) := by grind
    _ = 0 := by rw [hz]; grind

/-- Numerical side: two extra sites cannot change the first unpaid
moment of a degree-ten hull with two preceding zero moments. -/
theorem noTwoSiteLift (i0 i1 i2 t u : R) (old0 : i0=0) (old1 : i1=0)
    (new0 : i2-(t+u)*i1+(t*u)*i0=0) (unpaid : i2≠0) : False := by
  apply unpaid
  rw [old0,old1] at new0
  grind

/-- The exact scalar escape after freeing one of the ten original labels.
For the reduced hull U=S/(X-a), m_j denotes the integral of X^j U. -/
theorem oneReleasedClock (m0 m1 m2 m3 a r t u delta : R)
    (h1 : m1=a*m0) (h2 : m2=a*m1) (h3 : m3=a*m2+delta) :
    m3-(r+t+u)*m2+(r*t+r*u+t*u)*m1-r*t*u*m0 =
      delta-m0*(r-a)*(t-a)*(u-a) := by
  rw [h3,h2,h1]
  grind

#print axioms oneReleasedClock
#print axioms annihilatesNodal
#print axioms isolateGhost
#print axioms noTwoSiteLift
end RKCert.ReviewedNative.FrozenMidpointExtension
