module

public import BindRow00
public import BindRow01
public import BindRow02
public import BindRow03
public import BindRow04
public import BindRow05
public import BindRow06
public import BindRow07
public import BindRow08
public import BindRow09
public import BindRow10
public import BindRow11
public import BindRow12
public import BindRow13
public import BindRow14
public import BindRow15
public import BindRow16

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem graphRows (i : Nat) (hi : i<17) :
    (List.finRange 17).all (fun j=>addOK (sf i (j.val+1)) (sf i j.val) (af i j.val))=true ∧
    (idsB[i]! = zeroId ∨ (List.finRange 11).all (fun j=>mulOK (pf i (j.val+1)) (pf i j.val) (idsC[i]!))=true) ∧
    mulOK (tid[i]!) (idsB[i]!) (pf i 11)=true ∧ addOK (wid[i+1]!) (wid[i]!) (tid[i]!)=true ∧
    sf i 0=zeroId ∧ sf i 17=idsC[i]! ∧ pf i 0=oneId := by
  by_cases h0 : i=0
  · subst i;exact row_0
  by_cases h1 : i=1
  · subst i;exact row_1
  by_cases h2 : i=2
  · subst i;exact row_2
  by_cases h3 : i=3
  · subst i;exact row_3
  by_cases h4 : i=4
  · subst i;exact row_4
  by_cases h5 : i=5
  · subst i;exact row_5
  by_cases h6 : i=6
  · subst i;exact row_6
  by_cases h7 : i=7
  · subst i;exact row_7
  by_cases h8 : i=8
  · subst i;exact row_8
  by_cases h9 : i=9
  · subst i;exact row_9
  by_cases h10 : i=10
  · subst i;exact row_10
  by_cases h11 : i=11
  · subst i;exact row_11
  by_cases h12 : i=12
  · subst i;exact row_12
  by_cases h13 : i=13
  · subst i;exact row_13
  by_cases h14 : i=14
  · subst i;exact row_14
  by_cases h15 : i=15
  · subst i;exact row_15
  have h : i=16 := by omega
  subst i;exact row_16
theorem finalGates : wid[0]! = zeroId ∧ mulOK scaledId twelveId (wid[17]!)=true ∧ addOK idBush scaledId minusId=true := by decide +kernel
#print axioms graphRows
end ERKPhysical
