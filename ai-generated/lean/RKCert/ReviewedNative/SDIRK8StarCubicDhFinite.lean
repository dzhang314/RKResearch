module

public import Init

/-! Kernel arithmetic for the five true δ-rescaled head pivots and monic
augmented determinants over F₉₇₇[X]/f.  The vectors are emitted by dh_rescaled.py. -/

@[expose] public section
namespace RKCert.Portable.SDIRK8StarCubicDhFinite

abbrev Vec := List Nat
abbrev Mat := List (List Vec)

structure Mode where
  poly : Vec
  shape : Mat
  monicAug : Mat

-- BEGIN LEAN DH VECTORS
def modes : List Mode := [

  ⟨[467, 1], [[[159], [0], [942]], [[0], [159], [894]], [[509], [485], [936]]], [[[407], [103], [380], [473]], [[450], [636], [254], [630]], [[398], [824], [348], [224]], [[326], [77], [258], [766]]]⟩,
  ⟨[720, 1], [[[498], [0], [322]], [[0], [498], [845]], [[266], [402], [675]]], [[[248], [491], [299], [522]], [[89], [975], [763], [655]], [[525], [253], [407], [776]], [[585], [74], [301], [552]]]⟩,
  ⟨[414, 195, 1], [[[758, 59], [0, 0], [103, 198]], [[0, 0], [758, 59], [129, 604]], [[455, 339], [916, 486], [416, 290]]], [[[248, 174], [157, 203], [953, 400], [898, 350]], [[428, 99], [772, 481], [684, 843], [824, 92]], [[540, 402], [95, 319], [584, 45], [668, 390]], [[423, 377], [405, 873], [859, 238], [949, 752]]]⟩,
  ⟨[806, 588, 1], [[[905, 937], [0, 0], [645, 777]], [[0, 0], [905, 937], [463, 637]], [[140, 915], [916, 972], [570, 474]]], [[[780, 313], [524, 69], [792, 80], [670, 162]], [[125, 596], [318, 724], [960, 192], [455, 97]], [[1, 624], [972, 467], [785, 150], [1, 581]], [[509, 817], [900, 623], [498, 926], [145, 372]]]⟩,
  ⟨[642, 440, 556, 1], [[[232, 80, 942], [0, 0, 0], [369, 512, 32]], [[0, 0, 0], [232, 80, 942], [933, 591, 827]], [[632, 526, 549], [224, 139, 447], [428, 300, 562]]], [[[192, 451, 110], [244, 434, 268], [434, 415, 842], [210, 833, 465]], [[198, 557, 674], [741, 646, 357], [257, 384, 538], [401, 665, 21]], [[761, 41, 148], [687, 447, 765], [696, 369, 430], [25, 269, 83]], [[673, 71, 80], [309, 443, 253], [425, 537, 349], [639, 93, 965]]]⟩,
]
-- END LEAN DH VECTORS

def c (a : Vec) (i : Nat) : Nat := a[i]?.getD 0
def degree (m : Vec) := m.length - 1
def zeroVec (m : Vec) : Vec := List.replicate (degree m) 0

def addVec (m a b : Vec) : Vec :=
  (List.range (degree m)).map (fun i => (c a i + c b i) % 977)
def negVec (m a : Vec) : Vec :=
  (List.range (degree m)).map (fun i => (977 - c a i % 977) % 977)
def scaleVec (m a : Vec) (q : Nat) : Vec :=
  (List.range (degree m)).map (fun i => (q * c a i) % 977)

def mulX (m a : Vec) : Vec :=
  let top := c a (degree m - 1)
  (List.range (degree m)).map (fun i =>
    let prev := if i == 0 then 0 else c a (i-1)
    (prev + 977 - (top * c m i) % 977) % 977)

def mulVec (m a b : Vec) : Vec :=
  ((List.range (degree m)).foldl (fun acc i =>
    (addVec m acc.1 (scaleVec m acc.2 (c b i)), mulX m acc.2))
      (zeroVec m, a)).1

def det (m : Vec) : Nat → Mat → Vec
  | 0, _ => [1]
  | n+1, a =>
    let row := a[0]?.getD []
    (List.range (n+1)).foldl (fun acc j =>
      let minor := a.drop 1 |>.map (fun r => r.take j ++ r.drop (j+1))
      let z := mulVec m (row[j]?.getD []) (det m n minor)
      addVec m acc (if j % 2 == 0 then z else negVec m z))
      (zeroVec m)

def square (n : Nat) (r : Mat) : Bool :=
  r.length == n && r.all (fun v => v.length == n)

def verify (m : Mode) : Bool :=
  m.poly.getLast? == some 1 && square 3 m.shape && square 4 m.monicAug &&
  (det m.poly 3 m.shape).any (fun x => x != 0) &&
  (det m.poly 4 m.monicAug).any (fun x => x != 0)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem allFiveDhShapeAndMonicAugmentedRanks :
    modes.map (fun m => degree m.poly) = [1,1,2,2,3] ∧
    modes.all verify = true := by decide

theorem signedRearShapeDeflationCleared
    (d p a b g q r : Int)
    (hd : d ≠ 0)
    (htail : p * (a - b) + d * (g - q) = 0)
    (hcof : d * r = p * (a*a - b*b) - d*b*q) :
    r = -(a+b)*g + a*q := by
  have hs : (a-b)*(a+b) = a*a-b*b := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
    omega
  have hmul : p * (a*a-b*b) = (p*(a-b))*(a+b) := by
    rw [Int.mul_assoc, hs]
  have hneg : d*(q-g) = -(d*(g-q)) := by
    rw [Int.mul_sub, Int.mul_sub]
    omega
  have ht : p*(a-b) = d*(q-g) := by omega
  have hex : (q-g)*(a+b)-b*q = -(a+b)*g+a*q := by
    rw [Int.sub_mul, Int.mul_add q a b, Int.mul_comm q a,
      Int.mul_comm q b, Int.neg_mul, Int.mul_comm g (a+b)]
    omega
  have hc : d*r = d*(-(a+b)*g+a*q) := by
    calc
      d*r = p*(a*a-b*b)-d*b*q := hcof
      _ = d*((q-g)*(a+b)-b*q) := by
        rw [hmul, ht, Int.mul_assoc d (q-g), Int.mul_sub, Int.mul_assoc d b q]
      _ = d*(-(a+b)*g+a*q) := by rw [hex]
  have hv : d*(r-(-(a+b)*g+a*q)) = 0 := by rw [Int.mul_sub, hc]; omega
  have h := (Int.mul_eq_zero.mp hv).resolve_left hd
  omega

#print axioms allFiveDhShapeAndMonicAugmentedRanks
#print axioms signedRearShapeDeflationCleared
end RKCert.Portable.SDIRK8StarCubicDhFinite
