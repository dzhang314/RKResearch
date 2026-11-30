module

public import RealJets
public import ContextPay

@[expose] public section

namespace ERK12Native.Attach
open RKResearch RawFold PhysicalSource SourceBudget Finset
open scoped Matrix

set_option maxHeartbeats 500000
set_option maxRecDepth 15000
variable {v s : ℝ} (r : RootAt v s)

noncomputable def qv (w : Word) (i : Fin 20) : ℝ :=
  Qval (v:=v) (s:=s) w i.val

noncomputable def readMon (w : Word) (j : Nat) : ℝ :=
  (∑ i : Fin 20,qv (v:=v) (s:=s) (true::w) i*mon (C v s i) false j)-
  (∑ i : Fin 20,qv (v:=v) (s:=s) w i*mon (C v s i) true j)

noncomputable def readCoeff (w : Word) (n : Nat) (f : Nat→ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, f j*readMon (v:=v) (s:=s) w j

theorem readCongr (w : Word) (n : Nat) (a b : Nat→ℝ) (h : ∀ j<n,a j=b j) :
    readCoeff (v:=v) (s:=s) w n a=readCoeff (v:=v) (s:=s) w n b := by
  unfold readCoeff
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

theorem readAdd (w : Word) (n : Nat) (a b : Nat→ℝ) :
    readCoeff (v:=v) (s:=s) w n (fun j=>a j+b j) =
      readCoeff (v:=v) (s:=s) w n a+readCoeff (v:=v) (s:=s) w n b := by
  simp only [readCoeff,add_mul,Finset.sum_add_distrib]

theorem readSub (w : Word) (n : Nat) (a b : Nat→ℝ) :
    readCoeff (v:=v) (s:=s) w n (fun j=>a j-b j) =
      readCoeff (v:=v) (s:=s) w n a-readCoeff (v:=v) (s:=s) w n b := by
  simp only [readCoeff,sub_mul,Finset.sum_sub_distrib]

theorem readScale (w : Word) (n : Nat) (a : ℝ) (b : Nat→ℝ) :
    readCoeff (v:=v) (s:=s) w n (fun j=>a*b j) = a*readCoeff (v:=v) (s:=s) w n b := by
  simp only [readCoeff,mul_assoc,Finset.mul_sum]

theorem readTerms (w : Word) (n k : Nat) (f : Nat→Nat→ℝ) :
    readCoeff (v:=v) (s:=s) w n (fun j=>∑ i∈Finset.range k,f i j)=
       ∑ i∈Finset.range k,readCoeff (v:=v) (s:=s) w n (f i) := by
  simp only [readCoeff,Finset.sum_mul]
  exact Finset.sum_comm

private theorem jet_interchange (a : Fin 20→ℝ) (n : Nat) (p : Bool) (f : Nat→ℝ) :
    (∑ i : Fin 20,a i*jet (C v s i) p n f)=
      ∑ j ∈ Finset.range n,f j*(∑ i : Fin 20,a i*mon (C v s i) p j) := by
  simp only [jet,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem jetRead (w : Word) (n : Nat) (a : Nat→ℝ) :
    (∑ i : Fin 20,qv (v:=v) (s:=s) (true::w) i*jet (C v s i) false n a)-
    (∑ i : Fin 20,qv (v:=v) (s:=s) w i*jet (C v s i) true n a)=
    readCoeff (v:=v) (s:=s) w n a := by
  rw [jet_interchange,jet_interchange]
  simp only [readCoeff,readMon,mul_sub,Finset.sum_sub_distrib]

theorem readMonBinding (w : Word) (j : Nat) :
    readMon (v:=v) (s:=s) w j=paidMonomial (v:=v) (s:=s) w j := by
  unfold readMon paidMonomial
  simp only [qv,mon,C,X,Bool.false_eq_true,ite_false,ite_true,real_nat_int]
  rw [finite_list 20 (fun i=>Qval (v:=v) (s:=s) (true::w) i*((rawClock i).value v s)^j),
    finite_list 20 (fun i=>Qval (v:=v) (s:=s) w i*
      (((rawClock i).value v s)^(j+1)/(j+1:ℕ)))]

noncomputable def modeCoeff (k j : Nat) : ℝ := (HeadReplay.atC (modes k) j:ℝ)

theorem range_to_list (n : Nat) (f : Nat→ℝ) :
    (∑ j∈Finset.range n, f j)=((List.range n).map f).sum :=
  (Fin.sum_univ_eq_sum_range f n).symm.trans (finite_list n f)

include r in
theorem mode_jet_binding (k : Nat) (i : Fin 20) (p : Bool) (h : k<6) :
    jet (C v s i) p 7 (modeCoeff k)=P (v:=v) (s:=s) k i.val p := by
  have h0 := mode_forms r k (rawClockId i.val) p h (clockId_bound i.val i.isLt)
  unfold P
  rw [h0,jet,range_to_list]
  congr 1
  apply List.map_congr_left
  intro j _
  cases p <;> simp only [modeCoeff,C,rawClock,mon,Bool.false_eq_true,ite_false,
    ite_true,real_nat_int] <;> ring

include r in
theorem modeBinding (w : Word) (k : Nat) (hk : k<6) :
    readCoeff (v:=v) (s:=s) w 7 (modeCoeff k)=paidMode (v:=v) (s:=s) w k := by
  rw [←jetRead]
  simp only [mode_jet_binding r k _ _ hk,qv,paidMode]
  rw [finite_list 20 (fun i=>Qval (v:=v) (s:=s) (true::w) i*P (v:=v) (s:=s) k i false),
    finite_list 20 (fun i=>Qval (v:=v) (s:=s) w i*P (v:=v) (s:=s) k i true)]


end ERK12Native.Attach
#print axioms ERK12Native.Attach.modeBinding
