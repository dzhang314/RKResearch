module

/-! Exact integer certificates for the clean prefix split. All lists are ascending. -/@[expose] public section
namespace RKResearch.ERK11LinearFiveCleanFibreArithmetic
def c0 : List Int := [20679, -180162, 687612, -1497160, 2029224, -1750336, 937440, -284928, 37632]
def c1 : List Int := [-67986, 621630, -2505826, 5776920, -8287720, 7551488, -4260480, 1360128, -188160]
def c2 : List Int := [51948, -490578, 2048076, -4892496, 7268016, -6850368, 3994368, -1317120, 188160]
def d0 : List Int := [480, -3515, 10792, -17668, 16184, -7840, 1568]
def d1 : List Int := [-1605, 12475, -41090, 72380, -71176, 36848, -7840]
def d2 : List Int := [1242, -10038, 34538, -63588, 65296, -35280, 7840]
def mesh : List Int := [-1341, 18519, -114354, 406354, -908544, 1322552, -1253616, 746816, -254016, 37632]
def q0 : List Int := [558, -2184, 3248, -2184, 560]
def q1 : List Int := [-792, 3290, -5292, 3920, -1120]
def ba : List Int := [1675659649513415907, -21013538015717370252, 116255854618793547842, -360613294163449143012, 679566718939791518752, -795296108295499672848, 564912155406943650208, -223001621331067531008, 37526307935776654848]
def bb : List Int := [64912126519298512506, -530608024883362673808, 1887118249027342750608, -3727956658607809032048, 4378457900797804500768, -3046241543712892335552, 1161915991575058473600, -187631539678883274240]
def bn : List Int := [5810543624266290]

def coefficient (f : List Int) (i : Nat) : Int := f[i]?.getD 0
def convolution (f g : List Int) (i : Nat) : Int :=
  (List.range (i+1)).foldl (fun s j => s + coefficient f j * coefficient g (i-j)) 0
def cross (a b c d p q : List Int) : Bool :=
  (List.range (max (a.length+b.length) (max (c.length+d.length) (p.length+q.length)))).all
    (fun i => convolution a b i - convolution c d i == convolution p q i)
def bezout (a b c d e : List Int) : Bool :=
  (List.range (max e.length (max (a.length+b.length) (c.length+d.length)))).all
    (fun i => convolution a b i + convolution c d i == coefficient e i)

theorem constantCoefficient : cross d0 c2 c0 d2 mesh q0 = true := by decide
theorem linearCoefficient : cross d1 c2 c1 d2 mesh q1 = true := by decide
theorem nonzeroLeadingCoefficient :
    bezout c2 ba mesh bb bn = true ∧ bn = [5810543624266290] := by decide

end RKResearch.ERK11LinearFiveCleanFibreArithmetic
#print axioms RKResearch.ERK11LinearFiveCleanFibreArithmetic.constantCoefficient
#print axioms RKResearch.ERK11LinearFiveCleanFibreArithmetic.linearCoefficient
#print axioms RKResearch.ERK11LinearFiveCleanFibreArithmetic.nonzeroLeadingCoefficient
