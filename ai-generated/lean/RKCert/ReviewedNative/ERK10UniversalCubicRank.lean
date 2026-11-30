module

public import Init

@[expose] public section
namespace RKResearch.ERK10UniversalCubicRank
open Lean.Grind
variable {K : Type} [CommRing K]
def B (x : K) := (x-1)*(42*x^4-84*x^3+56*x^2-14*x+1)
theorem fullLobattoDouble (x : K) :
  16*(29764896*x^4-33614784*x^3+12172160*x^2-1530620*x+52189)*B x+
  (-14882448*x^4+39131064*x^3-35017780*x^2+11615870*x-846647)*B (2*x)=11623 := by
  unfold B; grind only
def det3 (a b c e f g h i j : K) := a*(f*j-g*i)-b*(e*j-g*h)+c*(e*i-f*h)
def row30 (p q y : K) := 2*p*(4*p^2-3*p*q-(p-q)*y)
def row31 (p q : K) := 4*(3*p-2*q)*p^3
def row32 (p q : K) := 4*(3*p-2*q)*q^3
def row40 (p y : K) := -2*p^2*(y-p)
def row41 (p q : K) := p^3*(3*p-2*q)
def row42 (p q : K) := q^2*(3*p-2*q)^2
def lhs1 (p q y : K) := -5*p*q+3*p*y+4*q^2-3*q*y
def lhs2 (p q y : K) := p*q+3*p*y-2*q^2
theorem homogeneousMinors (p q y : K) :
    det3 2 (2*p) (2*q) (2*p) (3*p^2) (3*q^2)
      (row30 p q y) (row31 p q) (row32 p q)=4*p^2*q*(p-q)*lhs1 p q y ∧
    det3 2 (2*p) (2*q) (2*p) (3*p^2) (3*q^2)
      (row40 p y) (row41 p q) (row42 p q)=4*p^2*q*(p-q)*lhs2 p q y := by
  unfold det3 row30 row31 row32 row40 row41 row42 lhs1 lhs2
  constructor <;> grind only
theorem differences (p q y : K) :
    lhs1 p q y-lhs2 p q y=3*q*(2*q-2*p-y) ∧
    lhs2 p q (2*(q-p))=(3*p-2*q)*(q-2*p) := by
  unfold lhs1 lhs2; constructor <;> grind only
theorem augmented (p q y : K) :
    -y^2*det3 (2*p) (3*p^2) (3*q^2) (row30 p q y) (row31 p q) (row32 p q)
      (row40 p y) (row41 p q) (row42 p q)+
    y^3*det3 2 (2*p) (2*q) (row30 p q y) (row31 p q) (row32 p q)
      (row40 p y) (row41 p q) (row42 p q)-
    (3*p-2*q)*y^4*det3 2 (2*p) (2*q) (2*p) (3*p^2) (3*q^2)
      (row40 p y) (row41 p q) (row42 p q)=
      -12*p^3*q*y^2*(y-p)*(p-q)*(3*p-2*q)*(y-q)^2 := by
  unfold det3 row30 row31 row32 row40 row41 row42; grind only
end RKResearch.ERK10UniversalCubicRank
#print axioms RKResearch.ERK10UniversalCubicRank.augmented
