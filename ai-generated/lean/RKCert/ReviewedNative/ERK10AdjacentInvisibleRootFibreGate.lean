module

public import Init

/-! Portable characteristic-free polynomial receipts for the common-root
cardinal test in the adjacent two-ghost, cyclic order-ten chart. The
finite-dimensional/rank and rooted pairing application is mathematical. -/

@[expose] public section
namespace RKResearch.ERK10AdjacentInvisibleRootFibreGate
open Lean.Grind
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {K : Type} [CommRing K]

def lob (x : K) : K := 42*x^4-84*x^3+56*x^2-14*x+1
def hull (x : K) : K := x*lob x
def hullDeriv (x : K) : K := 210*x^4-336*x^3+168*x^2-28*x+1

/-- Sixty times the primitive up to v of the divided difference
(H(X)-H(u))/(X-u). No division occurs in this definition. -/
def j60 (u v : K) : K :=
  504*v^5+(630*u-1260)*v^4+(840*u^2-1680*u+1120)*v^3+
  (1260*u^3-2520*u^2+1680*u-420)*v^2+60*(lob u)*v

private def coeff (u v : K) : K :=
  ((-4236981) + (u * (83662110 + (u * ((-1040607960) + (u * (1410038280 + (u * ((-672521850) + (v * (5101655580 + (v * ((-8905933260) + (5246965080 * v))))))) + (v * ((-11071462080) + (v * (19721184840 + ((-11552506560) * v))))))) + (v * (8717352000 + (v * ((-16351020000) + (9683442720 * v))))))) + (v * ((-1281889140) + (v * (2737431900 + ((-1757606760) * v))))))) + (v * (80300878 + (v * ((-190058862) + (128319996 * v))))))
private def quoH (u v : K) : K :=
  ((u * ((u * ((v * (84602296800 + (v * ((-684463380300) + (v * (1336320757800 + (v * ((-960328391400) + (157408952400 * v))))))))) + (u * v * ((-40351311000) + (v * (306099334800 + (v * ((-534355995600) + (314817904800 * v))))))))) + (v * ((-62436477600) + (v * (565342268400 + (v * ((-1326655499400) + (v * (1274675220000 + (v * ((-524693862000) + (104939301600 * v))))))))))))) + (v * (5019726600 + (v * ((-108131587200) + (v * (453967239600 + (v * ((-827504074950) + (v * (761451812100 + (v * ((-364639130100) + (78704476200 * v))))))))))))))
private def quoL (u v : K) : K :=
  ((-7897502) + (u * ((u * ((u * ((v * (21354384240 + (v * ((-301746503520) + (v * (346281596640 + ((-138630078720) * v))))))) + (u * v * ((-10677192120) + (v * (158291781480 + (v * ((-154231635600) + (62963580960 * v))))))))) + (v * ((-14236256160) + (v * (179431752360 + (v * ((-254442172320) + (116201312640 * v))))))))) + (v * (3559064040 + (v * ((-28663816440) + (v * (43445707200 + ((-21091281120) * v))))))))) + (v * ((-364783888) + (v * (1932870380 + (v * ((-3050626320) + (1539839952 * v))))))))
private def massQuo (v : K) : K :=
  ((-272) + (v * (4680 + (v * ((-22470) + (v * (44520 + (v * ((-39060) + (12600 * v))))))))))

theorem primitiveIdentity (u v : K) :
    coeff u v*j60 u v-quoH u v*hull u-quoL u v*lob v=7897502 := by
  unfold coeff j60 quoH quoL hull lob
  grind only

/-- Thus an invertible displayed constant makes the primitive a unit.
In particular the primitive cannot vanish over any characteristic-zero
field, including on the source/target diagonal. -/
theorem primitiveUnit (u v t : K) (hu : hull u=0) (lv : lob v=0)
    (ht : (7897502:K)*t=1) : ∃ s : K, j60 u v*s=1 := by
  have h := primitiveIdentity u v
  rw [hu,lv] at h
  refine ⟨coeff u v*t, ?_⟩
  calc
    _ = (coeff u v*j60 u v)*t := by grind only
    _ = _ := by grind

theorem primitiveNonzero (u v : K) (hu : hull u=0) (lv : lob v=0)
    (n : (7897502 : K)≠0) : j60 u v≠0 := by
  intro hz
  have h := primitiveIdentity u v
  rw [hu,lv,hz] at h
  apply n
  calc
    _ = coeff u v*0-quoH u v*0-quoL u v*0 := h.symm
    _ = 0 := by grind only

/-- The total nonterminal masked mass U satisfies
60(1-v)U = (1-v)j60(v,1)-2, using b_14=1/30. -/
theorem massIdentity (v : K) :
    (1-v)*hullDeriv v*((1-v)*j60 v 1-2)-2 = hull v*massQuo v := by
  unfold hullDeriv j60 hull lob massQuo
  grind only

theorem massNonzero (v m : K) (hu : hull v=0)
    (hm : 60*(1-v)*m=(1-v)*j60 v 1-2) (two : (2:K)≠0) : m≠0 := by
  intro hz
  have h := massIdentity v
  rw [hu,←hm,hz] at h
  grind

/-- First contact at a nonorigin fibre cannot have zero amplitude. -/
theorem firstContact (J a slope : K) (paid : J+a*slope=0) (j : J≠0) :
    a≠0 := by grind

/-- A nonzero same-clock literal transfer at the second of exactly two
masked rows forces different amplitudes. -/
theorem splitContact (J a b slope : K) (head : J+a*slope=0)
    (late : J+b*slope≠0) : a≠b := by grind

end RKResearch.ERK10AdjacentInvisibleRootFibreGate
#print axioms RKResearch.ERK10AdjacentInvisibleRootFibreGate.primitiveIdentity
#print axioms RKResearch.ERK10AdjacentInvisibleRootFibreGate.primitiveUnit
#print axioms RKResearch.ERK10AdjacentInvisibleRootFibreGate.primitiveNonzero
#print axioms RKResearch.ERK10AdjacentInvisibleRootFibreGate.massIdentity
#print axioms RKResearch.ERK10AdjacentInvisibleRootFibreGate.massNonzero
#print axioms RKResearch.ERK10AdjacentInvisibleRootFibreGate.firstContact
#print axioms RKResearch.ERK10AdjacentInvisibleRootFibreGate.splitContact
