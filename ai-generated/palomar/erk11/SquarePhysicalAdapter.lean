module

public import Adjoint
public import SquareJoin
public import PhysicalSplit
public import SquarePolynomialSemantic

@[expose] public section

namespace ERKPhysical.FinalQuadratic
open ERK11Square ERKShort Polynomial Finset
open scoped Matrix

private theorem oldOpcode {i : Nat} (h : i<1304) :
    ERKPhysical.opcode i=ERKShort.opcode i := by
  unfold ERKPhysical.opcode
  rw [if_pos h]

private theorem exactOldWire {k o a z : Nat} (h : wire k o a z=true) :
    a<o ∧ z<o ∧ kind o=k ∧ left o=a ∧ right o=z := by
  obtain ⟨ho,ha,hz,hk,hl,hr⟩:=wire_decode h
  exact ⟨ha,hz,by simpa [kind,oldOpcode ho] using hk,
    by simpa [left,oldOpcode ho] using hl,by simpa [right,oldOpcode ho] using hr⟩

private theorem exactTailWire {k o a z : Nat} (h : physWire k o a z=true) :
    a<o ∧ z<o ∧ kind o=k ∧ left o=a ∧ right o=z := by
  obtain ⟨_,ha,hz,hk,hl,hr⟩:=physWire_decode h
  exact ⟨ha,hz,hk,hl,hr⟩

private theorem addGate {o a z : Nat} (h : a<o ∧ z<o ∧ kind o=2 ∧ left o=a ∧ right o=z) :
    v o=v a+v z := by
  obtain ⟨ha,hz,hk,hl,hr⟩:=h
  apply add_sound
  simp only [addOK,Bool.or_eq_true]
  left
  exact _root_.decide_eq_true ⟨hk,ha,hz,Or.inl ⟨hl,hr⟩⟩

private theorem mulGate {o a z : Nat} (h : a<o ∧ z<o ∧ kind o=4 ∧ left o=a ∧ right o=z) :
    v o=v a*v z := by
  obtain ⟨ha,hz,hk,hl,hr⟩:=h
  apply mul_sound
  simp only [mulOK,Bool.or_eq_true]
  left
  exact _root_.decide_eq_true ⟨hk,ha,hz,Or.inl ⟨hl,hr⟩⟩

private theorem negGate {o a : Nat} (h : a<o ∧ 0<o ∧ kind o=3 ∧ left o=a ∧ right o=0) :
    v o= -v a := by
  obtain ⟨ha,_,hk,hl,_⟩:=h
  apply neg_sound
  simp only [negOK,Bool.or_eq_true]
  exact Or.inl (Or.inl (_root_.decide_eq_true ⟨hk,ha,hl⟩))

private theorem invGate {o a : Nat} (h : a<o ∧ 0<o ∧ kind o=5 ∧ left o=a ∧ right o=0) :
    v o=(v a)⁻¹ := by
  obtain ⟨ha,_,hk,hl,_⟩:=h
  apply inv_sound
  simp only [invOK,Bool.or_eq_true]
  exact Or.inl (_root_.decide_eq_true ⟨hk,ha,hl⟩)

private theorem litGate {o : Nat} {n : Int} (h : qwire o n 1=true) :
    v o=(n:ℝ) := by
  obtain ⟨ho,hk,_,hq⟩:=qwire_decode h
  exact literal_V n (by simpa [kind,oldOpcode ho] using hk)
    (by simpa [qc,ho,left,oldOpcode ho] using hq)

theorem actualSquareSem : SquareSem v Inv.inv where
  plus _ _ _ h:=addGate (exactOldWire h)
  times _ _ _ h:=mulGate (exactOldWire h)
  negative _ _ h:=negGate (exactOldWire h)
  inverse _ _ h:=invGate (exactOldWire h)
  qone _ h:=by simpa using litGate h
  qtwo _ h:=by simpa using litGate h

theorem actualTailSem : TailSem v Inv.inv where
  plus _ _ _ h:=addGate (exactTailWire h)
  times _ _ _ h:=mulGate (exactTailWire h)
  negative _ _ h:=negGate (exactTailWire h)
  inverse _ _ h:=invGate (exactTailWire h)

theorem actual_p_pair : v 6*(p 12-p 13)= -v 151 := by
  have h0 : p 12=v 4938 := congrArg v (by decide +kernel : pids[12]! =4938)
  have h1 : p 13=v 4939 := congrArg v (by decide +kernel : pids[13]! =4939)
  rw [h0,h1]
  exact signedShiftSplit actualSquareSem actualTailSem
    (mul_inv_cancel₀ (nz_sound (by decide +kernel) : v 3842≠0))

theorem repeatedComplementNZ : 1-v 3≠0 := by
  rw [←complement actualSquareSem]
  exact nz_sound (by decide +kernel)

private theorem uyNE : v 3-v 7≠0 := by
  have h : v 1290=v 3-v 7 := by
    rw [actualSquareSem.plus 1290 3 1289 (by decide +kernel),
      actualSquareSem.negative 1289 7 (by decide +kernel),sub_eq_add_neg]
  rw [←h]
  exact nz_sound (by decide +kernel)

theorem squareDenominatorNZ : (v 1209*(v 3-v 7))*v 1287≠0 :=
  mul_ne_zero (mul_ne_zero (nz_sound (by decide +kernel)) uyNE) (nz_sound (by decide +kernel))

noncomputable def baseH (i : Fin 17) : ℝ := Gpoly.eval ((A *ᵥ 1) i)
noncomputable def oldH (i : Fin 17) : ℝ :=
  baseH i + if i=12 then v 6 else if i=13 then -v 6 else 0

noncomputable def terminalSum : ℝ :=
  ∑ j : Fin 16,b j.castSucc*oldH j.castSucc

noncomputable def endH (i : Fin 17) : ℝ :=
  if i=16 then -terminalSum/b 16 else oldH i

theorem endH_zero_mean : ∑ i : Fin 17,b i*endH i=0 := by
  have hl (j : Fin 16) : j.castSucc ≠ (16:Fin 17) := by
    intro h
    have e:=congrArg Fin.val h
    change j.val=16 at e
    omega
  have hsum : (∑ j : Fin 16,b j.castSucc * endH j.castSucc)=terminalSum := by
    unfold terminalSum
    apply Finset.sum_congr rfl
    intro j _
    rw [endH, if_neg (hl j)]
  have he : Fin.last 16=(16:Fin 17) := rfl
  have hlast : endH 16 = -terminalSum/b 16 := by
    unfold endH
    rw [if_pos rfl]
  rw [Fin.sum_univ_castSucc, hsum, he, hlast]
  field_simp [final_weight_ne] <;> ring

private theorem base_terminal (hterminal : (A *ᵥ 1) 16=1) : baseH 16=v 1121 := by
  rw [baseH,hterminal,ge_literal]

private theorem reduce_three (f : Fin 17→ℝ)
    (h : ∀ i : Fin 17, i≠12 → i≠13 → i≠16 → f i=0) :
    ∑ i : Fin 17,f i=f 12+f 13+f 16 := by
  let S : Finset (Fin 17) := {12,13,16}
  have hz : ∀ i ∈ (Finset.univ : Finset (Fin 17)), i∉S → f i=0 := by
    intro i _ hi
    simp [S] at hi
    exact h i hi.1 hi.2.1 hi.2.2
  calc
    _ = ∑ i ∈ S,f i := (Finset.sum_subset (Finset.subset_univ S) hz).symm
    _ = _ := by simp [S];ring

/-- The genuine physical square, conditional only on the ordinary polynomial
moment bindings and the two actual clock and cardinal specializations.
All guarded denominators, literal split and terminal replacement are paid. -/
theorem native_square_of_poly_bindings
    (huClock : (A *ᵥ 1) 12=v 3) (hvClock : (A *ᵥ 1) 13=v 3)
    (hterminal : (A *ᵥ 1) 16=1)
    (hmean : ∑ i : Fin 17,b i*baseH i=v 137)
    (hbase : ∑ i : Fin 17,b i*(baseH i)^2=v 1103)
    (huCard : (b 12+b 13)*(v 1209*(v 3-v 7))=v 1252)
    (heCard : b 16*(v 1217*(1-v 7))=v 1287) :
    b ⬝ᵥ (fun i : Fin 17=>endH i*endH i)=0 := by
  have hbu : b 12*(1-v 3)=p 12 := by simpa [huClock] using old_complement 12 (by decide)
  have hbv : b 13*(1-v 3)=p 13 := by simpa [hvClock] using old_complement 13 (by decide)
  have gu : baseH 12=v 1113 := by rw [baseH,huClock,gu_literal]
  have gv : baseH 13=v 1113 := by rw [baseH,hvClock,gu_literal]
  have eu : endH 12=v 1113+v 6 := by
    simp [endH,oldH,gu,show (12:Fin 17)≠16 by decide]
  have ev : endH 13=v 1113-v 6 := by
    simp [endH,oldH,gv,show (13:Fin 17)≠16 by decide,
      show (13:Fin 17)≠12 by decide,sub_eq_add_neg]
  have same (i : Fin 17) (h1 : i≠12) (h2 : i≠13) (h3 : i≠16) : endH i=baseH i := by
    simp [endH,oldH,h1,h2,h3]
  have hm :
      (∑ i : Fin 17,b i*endH i)-(∑ i : Fin 17,b i*baseH i)
      =v 6*(b 12-b 13)+b 16*(endH 16-v 1121) := by
    rw [←Finset.sum_sub_distrib,
      reduce_three _ (fun i h1 h2 h3=>by rw [same i h1 h2 h3,sub_self]),
      eu,ev,gu,gv,base_terminal hterminal]
    ring
  rw [endH_zero_mean,hmean] at hm
  have hmh : v 137+v 6*(b 12-b 13)+b 16*(endH 16-v 1121)=0 := by linarith only [hm]
  have sq :=
    squareOfFrozenRoot actualSquareSem (b 12) (b 13) (b 16) (p 12) (p 13) (endH 16)
      (((v 1209*(v 3-v 7))*v 1287)⁻¹)
      (physical_constraints (7:Fin 8)) hbu hbv actual_p_pair
      (mul_inv_cancel₀ repeatedComplementNZ) hmh huCard heCard
      (mul_inv_cancel₀ squareDenominatorNZ)
  have hs :
      (∑ i : Fin 17,b i*(endH i)^2)-(∑ i : Fin 17,b i*(baseH i)^2)
      = square (v 1103) (v 1113) (v 1121) (v 6) (b 12) (b 13) (b 16) (endH 16) - v 1103 := by
    rw [←Finset.sum_sub_distrib,
      reduce_three _ (fun i h1 h2 h3=>by rw [same i h1 h2 h3,sub_self]),
      eu,ev,gu,gv,base_terminal hterminal,square]
    ring
  rw [sq,hbase] at hs
  unfold dotProduct
  simp only [←pow_two]
  linarith only [hs]

#print axioms actualSquareSem
#print axioms actualTailSem
#print axioms native_square_of_poly_bindings

end ERKPhysical.FinalQuadratic

