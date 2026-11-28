module

public import Init

@[expose] public section

namespace RKCert.ERK10OriginTwoAdic

set_option maxHeartbeats 0
set_option maxRecDepth 20000

def fixedK : Array (Array Int) := #[#[-201132,1194600,-2131656,1175400],#[-2139520,17160328,-37917848,24566280],#[-132561,-92238,1947198,-2087790]]
def fixedP : Array Int := #[279431049637,-4554406781024,28600367058824,-88602057413920,144244189321696,-118122355523040,38332379156400]
def qByR : Array (Array Int) := #[#[4800,-225600,4876425,-62778360,532604448,-3139406592,13252790028,-40743669312,91824759648,-151264189440,179633264580,-149387868000,82369980000,-26989200000,3969000000],#[-57600,2747520,-60177360,784569336,-6739173792,40207333008,-171730725432,533920758768,-1216278323568,2024183921760,-2427385418640,2037613536000,-1133625780000,374673600000,-55566000000],#[276480,-13357440,295928136,-3900828024,33869965368,-204219616272,881230510848,-2766985080048,6363281931552,-10686833730720,12928015059120,-10943773444800,6138243720000,-2044828800000,305613000000],#[-679680,33192576,-742518864,9879019056,-86562834552,526618638288,-2292286067568,7258517233632,-16829062579728,28486865443680,-34724181169440,29612241187200,-16728869304000,5612166000000,-844603200000],#[905472,-44623872,1006453584,-13496402880,119176342848,-730548970704,3203626718880,-10217764027296,23856960683808,-40659584787360,49892612404320,-42824635761600,24347317176000,-8219322720000,1244678400000],#[-622080,30896640,-701740800,9473695200,-84208743360,519561161280,-2292955287840,7358951476800,-17287056763200,29638604943360,-36582122707200,31580632339200,-18056727360000,6130041120000,-933508800000],#[172800,-8640000,197424000,-2680776000,23964746400,-148693708800,659862529200,-2129288414400,5028745932000,-8667212198400,10753301664000,-9330820531200,5362252358400,-1829677248000,280052640000]]

def kv (s j : Nat) : Int := (fixedK.getD s #[]).getD j 0

def sumN (n : Nat) (f : Nat → Int) : Int :=
  (List.range n).foldl (fun z j => z+f j) 0

def convol (a b n : Nat) : Int :=
  sumN (n+1) (fun j => kv a j * kv b (n-j))

def fixedDiscriminant : Bool :=
  (List.range 7).all fun j =>
    decide (convol 1 1 j - 4*convol 0 2 j = 16*fixedP.getD j 0)

def affineFixed (r : Int) : Int :=
  sumN 7 (fun j => fixedP.getD j 0*r^j)

def poleFixed (u : Int) : Int :=
  sumN 7 (fun j => fixedP.getD j 0*(2*u)^(6-j))

def fixedResidues : Bool :=
  (List.range 8).all fun i =>
    decide (affineFixed (Int.ofNat i) % 8 = 5 ∧ poleFixed (Int.ofNat i) % 128 = 48)

def choose (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => if k < n then choose n k * (n-k) / (k+1) else 0

def translation (start stride : Int) (pole : Bool) (j k : Nat) : Int :=
  (if pole then (2:Int)^(6-j) else 1) *
    (sumN (15-k) (fun s =>
      ((qByR.getD j #[]).getD (s+k) 0) * Int.ofNat (choose (s+k) k) * start^s)
      * stride^k)

def uniformCheck (start stride : Int) (pole : Bool) (scale : Nat) (unit : Int) : Bool :=
  let D : Int := 2^scale
  let polys := (List.range 7).map fun j =>
    (List.range 15).map fun k => translation start stride pole j k
  polys.all (fun L => L.all (fun z => decide (z % D = 0))) &&
    (List.range 8).all fun t =>
      let e := (List.range 7).map fun j =>
        sumN 15 (fun k => (((polys[j]?.getD [])[k]?.getD 0)/D) * Int.ofNat t ^ k)
      (List.range 8).all fun v =>
        decide (sumN 7 (fun j => e[j]?.getD 0 *
          (Int.ofNat v)^(if pole then 6-j else j)) % 8 = unit)

theorem fixedDisc : fixedDiscriminant = true := by decide +kernel
theorem fixedMod8 : fixedResidues = true := by decide +kernel
#print axioms RKCert.ERK10OriginTwoAdic.fixedDisc
#print axioms RKCert.ERK10OriginTwoAdic.fixedMod8

theorem uniform0 : uniformCheck 4 8 false 4 5 = true := by decide +kernel
#print axioms RKCert.ERK10OriginTwoAdic.uniform0
theorem uniform1 : uniformCheck 4 8 true 8 3 = true := by decide +kernel
#print axioms RKCert.ERK10OriginTwoAdic.uniform1
theorem uniform2 : uniformCheck 8 16 true 8 3 = true := by decide +kernel
#print axioms RKCert.ERK10OriginTwoAdic.uniform2
theorem uniform3 : uniformCheck 16 32 false 6 7 = true := by decide +kernel
#print axioms RKCert.ERK10OriginTwoAdic.uniform3
theorem uniform4 : uniformCheck 16 32 true 8 3 = true := by decide +kernel
#print axioms RKCert.ERK10OriginTwoAdic.uniform4
theorem uniform5 : uniformCheck 0 32 false 6 3 = true := by decide +kernel
#print axioms RKCert.ERK10OriginTwoAdic.uniform5
theorem uniform6 : uniformCheck 0 32 true 8 3 = true := by decide +kernel
#print axioms RKCert.ERK10OriginTwoAdic.uniform6

end RKCert.ERK10OriginTwoAdic
