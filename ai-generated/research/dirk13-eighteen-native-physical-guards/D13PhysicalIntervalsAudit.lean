module

public import D13PhysicalIntervalsCore

@[expose] public section
namespace D13RationalRoot.PhysicalIntervals

def guardBox0 : Box := ⟨(-12195529167077542980746485727248408076878219234336415359394),(-12195529167077542980746485717107203275052384022362789716386)⟩
def guardBox1 : Box := ⟨7607475585659241687304389539340996939733498217660565624383,7607475585659241687304389549482201741559333429634191267391⟩
def guardBox2 : Box := ⟨(-1598349108763407166478855737674249956131295345374044343058),(-1598349108763407166478855727533045154305460133400418700050)⟩
def guardBox3 : Box := ⟨(-522242205161685021934932460754879500126282466641720412255),(-522242205161685021934932450613674698300447254668094769247)⟩
def guardBox4 : Box := ⟨(-441197486249041585347219005506086914720390438993735335482),(-441197486249041585347218995364882112894555227020109692474)⟩
def guardBox126 : Box := ⟨1241385818122675981348292173304507862720850931720439780772,1241385818122675981348292207068453486186602390552054167694⟩
def guardBox277 : Box := ⟨(-1961716677727160324102770896030973188276511473032663858694),(-1961716677727160324102766300493827649832198756032118875437)⟩
def guardBox415 : Box := ⟨(-617676480748658219486106607708521680608546614591229469675),(-617676480748658219486106593510834958052377317828153569463)⟩
def guardBox427 : Box := ⟨(-561524073407871108623733279735019709644133285992026790614),(-561524073407871108623733266828031780047615743480139608603)⟩
def guardBox439 : Box := ⟨132359245874712475604165698609464633868366568106032907742,132359245874712475604165701651826074416117131698120600645⟩
def guardBox451 : Box := ⟨(-534705226485715487618020972983536229253327999278594147513),(-534705226485715487618020959980203569370217217835475528354)⟩
def guardBox463 : Box := ⟨36706741079495645808853336962234008266494120252852101050,36706741079495645808853338518754777991151914776358612390⟩
def guardBox693 : Box := ⟨476251834660910256185323532397071763490214685014727318716820,476251834660910256187039904594467910694073884702079635390690⟩
def guardBox697 : Box := ⟨(-4590407499233763542331192401704466596060490702568816214207920),(-4590407499233763542310847880445262232760054223791830032383240)⟩
def guardBox701 : Box := ⟨14272675728649166562599008784992874051658705095381487622410960,14272675728649166562672058526573645889282578323742126186929800⟩
def guardBox705 : Box := ⟨(-17805255760448772592985015898867688207503308326325987829300480),(-17805255760448772592883544106478809671200975600225579963875080)⟩
def guardBox709 : Box := ⟨7726162482701348550667162247622117713201176356665793849479040,7726162482701348550715046765313073843613896942498953413680020⟩

def densityCoeffBoxes : List Box :=
  [guardBox693,guardBox697,guardBox701,guardBox705,guardBox709]

def scalarBoxes (i : Fin 12) : Box :=
  #[zeroB,oneB,guardBox4,guardBox415,guardBox427,guardBox439,
    guardBox451,guardBox463,rootWindow 0,rootWindow 1,rootWindow 2,rootWindow 3][i.val]!

def fenceSide (i : Fin 4) (upper : Bool) : Bool :=
  i.val % 2 == upper.toNat

theorem fences_ok :
    ∀ (i : Fin 4) (u : Bool), side (fenceSide i u)
      (horner boxOps (rootEnd i u) densityCoeffBoxes) := by decide +kernel

set_option maxRecDepth 30000 in
theorem cofactors_ok :
    ∀ i : Fin 12, side (cofSide i) (cof boxOps scalarBoxes i) := by decide +kernel

theorem differences_ok :
    ∀ i : Fin 12, side (diffSide i) (diffProd boxOps scalarBoxes i) := by decide +kernel

def rflCopy (i : Fin 4) : Box := oneB.sub (rootWindow i)

def ratioInverse := ((rflCopy 2).inv?).getD zeroB

theorem ratio_inverse_ok : (rflCopy 2).inv?=some ratioInverse := by decide +kernel

def ratioBox : Box := (rflCopy 3).mul ratioInverse

abbrev excludesZero (b : Box) : Prop := b.hi < 0 ∨ 0 < b.lo

def boxApart (b : Box) : Bool := decide (excludesZero b)

theorem poles_ok : ((poles boxOps ratioBox).all boxApart) = true := by decide +kernel

theorem restoration_ok : 0 < (sigma boxOps (rflCopy 2) (rflCopy 3) (rflCopy 1)).lo := by decide +kernel

theorem shift_ok : 0 < (guardBox2.sub guardBox277).lo := by decide +kernel

#print axioms fences_ok
#print axioms cofactors_ok
#print axioms differences_ok
#print axioms ratio_inverse_ok
#print axioms poles_ok
#print axioms restoration_ok
#print axioms shift_ok

def invS := guardBox4.inv?.getD zeroB
def invGamma := guardBox709.inv?.getD zeroB
def invCofA := (cof boxOps scalarBoxes 8).inv?.getD zeroB
def invCofB := (cof boxOps scalarBoxes 9).inv?.getD zeroB

theorem invS_ok : guardBox4.inv?=some invS := by decide +kernel
theorem invGamma_ok : guardBox709.inv?=some invGamma := by decide +kernel
theorem invCofA_ok : (cof boxOps scalarBoxes 8).inv?=some invCofA := by decide +kernel
theorem invCofB_ok : (cof boxOps scalarBoxes 9).inv?=some invCofB := by decide +kernel

def newHeadBox (i : Fin 4) (iv : Box) : Box :=
  (((powers boxOps guardBox4 4).mul invGamma).mul (rootWindow i)).mul iv |>.neg

def tapClock (i : Fin 9) : Box :=
  #[zeroB,oneB,Box.literal 7 5,oneB,Box.literal 14 11,Box.literal (-3) 10,
    guardBox1,guardBox3,(rootWindow 0).mul invS][i.val]!

def tapG (i : Fin 9) : Box :=
  #[zeroB,Box.literal 1 6,zeroB,Box.literal (-1) 6,zeroB,zeroB,zeroB,zeroB,zeroB][i.val]!

def tapH (i : Fin 9) : Box :=
  #[zeroB,zeroB,Box.literal 343 1800,Box.literal 5 12,Box.literal 8575 43923,
    guardBox0,guardBox126,guardBox2,newHeadBox 0 invCofA][i.val]!

def tapBoxes {n : Nat} (hn : n≤9) := causalMatrix boxOps tapClock tapG tapH hn

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem tap7_ok : pivotCheck (tapBoxes (n:=7) (by decide)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem tap8_ok : pivotCheck (tapBoxes (n:=8) (by decide)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem tap9_ok : pivotCheck (tapBoxes (n:=9) (by decide)) = true := by decide +kernel

#print axioms tap7_ok
#print axioms tap8_ok
#print axioms tap9_ok
end D13RationalRoot.PhysicalIntervals
