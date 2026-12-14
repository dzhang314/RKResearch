module

public import RKCert.ReviewedNative.SDIRK8CenteredArmCircuit
public import RKCert.ReviewedNative.SDIRK8PrimitiveMArmData
public import RKCert.ReviewedNative.SDIRK8CenterMProduct

@[expose] public section

/-! Input wiring and readout for the primitive centered-m arm. The four
arithmetic assertions are separate small replay targets. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveMArm

open IntegerPolyRootReplay IntegerPolyRootReplay.ScaledResidueChain

def centerLeaf : Value :=
  ⟨centerScale, CenterMProduct.centerM.map (fun a => a / centerScale)⟩

def fixedLeaf (k : Nat) : Value := ⟨1,CenterAProduct.fixedSquare k⟩

def squareRow : Row := ⟨squareOut,squareWitness⟩
def leftRow : Row := ⟨leftOut,leftWitness⟩
def rightRow : Row := ⟨rightOut,rightWitness⟩
def pairRow : Row := ⟨pairOut,pairWitness⟩
def differenceRow : Row := ⟨differenceOut,differenceWitness⟩
def tripleRow : Row := ⟨tripleOut,tripleWitness⟩
def armRow : Row := ⟨armOut,armWitness⟩

def squareEnv : List Value := [centerLeaf]
def pairEnv : List Value := [fixedLeaf 1,fixedLeaf 4,squareOut]
def prefixEnv : List Value := [fixedLeaf 7,squareOut,pairOut,centerLeaf]
def suffixEnv : List Value := (prefixEnv ++ [differenceRow.out]) ++ [tripleRow.out]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem center_reassembled :
    scale centerLeaf.content centerLeaf.residue = CenterMProduct.centerM := by
  decide +kernel

theorem center_read {K : Type*} [CommRing K] (x : K) :
    centerLeaf.read x = eval CenterMProduct.centerM x := by
  rw [Value.read, center_reassembled]

theorem fixed_read {K : Type*} [CommRing K] (k : Nat) (x : K) :
    (fixedLeaf k).read x = (eval (CenterAProduct.fixedCenter k) x)^2 := by
  simp only [Value.read, fixedLeaf, eval_scale, Int.cast_one, one_mul,
    CenterAProduct.fixedSquare, eval_mul, pow_two]

theorem eval_arm {K : Type*} [CommRing K] {x : K} (root : eval P x = 0)
    (hs : traceOK P squareEnv CenteredArm.squareOps [squareRow])
    (hp : traceOK P pairEnv CenteredArm.pairOps [leftRow,rightRow,pairRow])
    (ht : traceOK P prefixEnv CenteredArm.tailPrefix [differenceRow,tripleRow])
    (hc : traceOK P suffixEnv CenteredArm.tailSuffix [armRow]) :
    armOut.read x =
      eval CenterMProduct.centerM x *
        ((((eval (CenterAProduct.fixedCenter 1) x)^2 - (eval CenterMProduct.centerM x)^2) *
          ((eval (CenterAProduct.fixedCenter 4) x)^2 - (eval CenterMProduct.centerM x)^2)) *
          ((eval (CenterAProduct.fixedCenter 7) x)^2 - (eval CenterMProduct.centerM x)^2)) := by
  have h₀ : squareOut.read x = (centerLeaf.read x)^2 :=
    CenteredArm.square_read root centerLeaf squareRow hs
  rw [center_read x] at h₀
  have h₁ := CenteredArm.pair_read root (fixedLeaf 1) (fixedLeaf 4) squareOut
    leftRow rightRow pairRow hp
  have h₂ : pairOut.read x = _ := h₁
  rw [fixed_read 1 x, fixed_read 4 x, h₀] at h₂
  have h₃ := CenteredArm.tail_read root (fixedLeaf 7) squareOut pairOut centerLeaf
    differenceRow tripleRow armRow ht hc
  rw [center_read x, h₂, fixed_read 7 x, h₀] at h₃
  exact h₃

end RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveMArm
