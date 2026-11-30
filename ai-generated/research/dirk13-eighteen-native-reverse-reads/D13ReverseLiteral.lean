module

public import D13TailReads
public import RKCert.ReviewedNative.DIRK13HermiteReversePrefix

@[expose] public section

namespace RKResearch.Certified.Graded.DIRK13Tail

open D13RationalRoot RKResearch.Certified.Graded.DIRK13Density
open RKResearch.Certified.Graded.DIRK13Hermite
open D13RationalRoot.PhysicalIntervals (feature_real)
open scoped Matrix
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

abbrev V10 := Fin 10→ℝ
abbrev M10 := Matrix (Fin 10) (Fin 10) ℝ

def target (K Y G H : ℝ) (m : Nat) : ℝ :=
  if a : m<6 then Y^(m+1)/((m+1:ℕ):ℝ)+G*gSc ⟨m,a⟩+H*hSc K Y ⟨m,a⟩
  else if m=6 then G/2+H else if m=7 then QAt K Y*H else RAt K Y*H

def readTarget (x : V8) (r : Fin 4→ℝ) (i : Fin 10) (m : Nat) :=
  target (k x) (newY x r i) (newG i) (newH x r i) m

theorem cut_power (x : V8) (r : Fin 4→ℝ) {n m : Nat} (A : n≤10) (B : m<6) :
    cut (actualFeature x r m) A=(ycut x r A)^m := by
  funext i
  simp [cut,ycut,actualFeature,feature_real,B]
theorem cut_G (x : V8) (r : Fin 4→ℝ) {n : Nat} (A : n≤10) :
    cut (actualFeature x r 6) A=gcut A := by
  funext i
  simp [cut,gcut,actualFeature,feature_real]
theorem cut_H (x : V8) (r : Fin 4→ℝ) {n : Nat} (A : n≤10) :
    cut (actualFeature x r 7) A=hcut x r A := by
  funext i
  simp [cut,hcut,actualFeature,feature_real]
theorem cut_YH (x : V8) (r : Fin 4→ℝ) {n : Nat} (A : n≤10) :
    cut (actualFeature x r 8) A=ycut x r A*hcut x r A := by
  funext i
  simp [cut,ycut,hcut,actualFeature,feature_real]

def rowRead (x : V8) (r : Fin 4→ℝ) {n : Nat} (A : n≤10)
    (t : Fin n→ℝ) (m : Nat) : ℝ := row t (cut (actualFeature x r m) A)

private theorem row_sum_flip (x : V8) (r : Fin 4→ℝ) {n : Nat} (A : n≤10) (t : Fin n→ℝ) (m : Nat) :
    rowRead x r A t m = ∑ j : Fin n, actualFeature x r m (j.castLE A)*t j := by
  simp only [rowRead,row_apply,dotProduct,cut]
  exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)

private theorem pure_target7 (x : V8) (r : Fin 4→ℝ) (j : Fin 6) :
    readTarget x r (6:Fin 10) j.val =
      (v x)^(j.val+1)/((j.val+1:ℕ):ℝ)+fifthAmp x*hSc (k x) (v x) j := by
  unfold readTarget
  rw [show newY x r 6=v x from rfl,show newG 6=0 from rfl,
    show newH x r 6=fifthAmp x from rfl]
  simp only [target,dite_eq_left j.isLt,zero_mul,add_zero]
private theorem pure_target8 (x : V8) (r : Fin 4→ℝ) (j : Fin 6) :
    readTarget x r (7:Fin 10) j.val =
      (w x)^(j.val+1)/((j.val+1:ℕ):ℝ)+h x*hSc (k x) (w x) j := by
  unfold readTarget
  rw [show newY x r 7=w x from rfl,show newG 7=0 from rfl,
    show newH x r 7=h x from rfl]
  simp only [target,dite_eq_left j.isLt,zero_mul,add_zero]

private theorem extend7 (x : V8) (S : SelectedRoot x) (r : Fin 4→ℝ) (t : Fin 7→ℝ)
    (h : ∀ j : Fin 7, rowRead x r (by decide : 7≤10) t j.val = readTarget x r 6 j.val) :
    ∀ j : Fin 9, rowRead x r (by decide : 7≤10) t j.val = readTarget x r 6 j.val := by
  have p (j : Fin 6) := h (j.castLE (by decide))
  have g : rowRead x r (by decide : 7≤10) t 6=readTarget x r 6 6 := h (6:Fin 7)
  rw [rowRead,cut_G] at g
  have gg : row t (gcut (by decide))=fifthAmp x := by
    rw [g]
    simp [readTarget,target,newG,newH]
  have pp (j : Fin 6) : row t ((ycut x r (by decide))^j.val)=
      (v x)^(j.val+1)/((j.val+1:ℕ):ℝ)+fifthAmp x*hSc (k x) (v x) j := by
    simpa only [rowRead,Fin.val_castLE,cut_power x r _ j.isLt,pure_target7] using p j
  obtain ⟨H,YH⟩ := reads_paid7 x S r t pp gg
  intro j
  fin_cases j
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4
  · exact h 5
  · exact h 6
  · simpa [rowRead,cut_H,readTarget,target,newY,newH] using H
  · simpa [rowRead,cut_YH,readTarget,target,newY,newH] using YH

private theorem extend8 (x : V8) (S : SelectedRoot x) (r : Fin 4→ℝ) (t : Fin 8→ℝ)
    (q : ∀ j : Fin 8, rowRead x r (by decide : 8≤10) t j.val = readTarget x r 7 j.val) :
    ∀ j : Fin 9, rowRead x r (by decide : 8≤10) t j.val = readTarget x r 7 j.val := by
  have p (j : Fin 6) := q (j.castLE (by decide))
  have g : rowRead x r (by decide : 8≤10) t 6=readTarget x r 7 6 := q (6:Fin 8)
  rw [rowRead,cut_G] at g
  have gg : row t (gcut (by decide))=h x := by
    rw [g]
    simp [readTarget,target,newG,newH]
  have pp (j : Fin 6) : row t ((ycut x r (by decide))^j.val)=
      (w x)^(j.val+1)/((j.val+1:ℕ):ℝ)+h x*hSc (k x) (w x) j := by
    simpa only [rowRead,Fin.val_castLE,cut_power x r _ j.isLt,pure_target8] using p j
  have hh : row t (hcut x r (by decide))=QAt (k x) (w x)*h x := by
    have z : rowRead x r (by decide : 8≤10) t 7=readTarget x r 7 7 := q (7:Fin 8)
    simpa [rowRead,cut_H,readTarget,target,newY,newH] using z
  have tail := reads_paid8 x S r t pp gg hh
  intro j
  fin_cases j
  · exact q 0
  · exact q 1
  · exact q 2
  · exact q 3
  · exact q 4
  · exact q 5
  · exact q 6
  · exact q 7
  · simpa [rowRead,cut_YH,readTarget,target,newY,newH] using tail

open RKResearch.Certified.Graded.DIRK13Hermite in
private theorem P_at_native (K Y : ℝ) : PAt K Y=NativePrefix.P Y := by
  unfold PAt NativePrefix.P
  ring
open RKResearch.Certified.Graded.DIRK13Hermite in
private theorem Q_at_native (K Y : ℝ) : QAt K Y=NativePrefix.Q Y := by
  unfold QAt NativePrefix.Q
  ring
open RKResearch.Certified.Graded.DIRK13Hermite in
private theorem C_at_native (K Y : ℝ) : CAt K Y=NativePrefix.C K Y := by
  unfold CAt NativePrefix.C
  ring
open RKResearch.Certified.Graded.DIRK13Hermite in
private theorem R_at_native (K Y : ℝ) : RAt K Y=NativePrefix.R K Y := by
  unfold RAt NativePrefix.R
  ring

open RKResearch.Certified.Graded.DIRK13Hermite.NativePrefix in
private theorem old_six_parts (x : V8) (r : Fin 4→ℝ) :
    ycut x r (n:=6) (by decide)=y ∧ gcut (n:=6) (by decide)=g ∧
    hcut x r (n:=6) (by decide)=NativePrefix.h (k x) := by
  refine ⟨?_,?_,?_⟩
  · funext i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> rfl
  · funext i
    fin_cases i <;> norm_num [hcut,cut,newH,NativePrefix.h]

open RKResearch.Certified.Graded.DIRK13Hermite.NativePrefix in
private theorem old_six_target (x : V8) (r : Fin 4→ℝ) (S : SelectedRoot x)
    (i : Fin 6) (j : Fin 9) :
    rowRead x r (by decide : 6≤10) ((taps (k x)) i) j.val =
      readTarget x r (i.castLE (by decide)) j.val := by
  have ek : eqn (k x)=0 := selected_k_zero x S
  obtain ⟨ey,eg,eh⟩ := old_six_parts x r
  have Yi : newY x r (i.castLE (by decide))=y i := congrFun ey i
  have Gi : newG (i.castLE (by decide))=g i := congrFun eg i
  have Hi : newH x r (i.castLE (by decide))=NativePrefix.h (k x) i := congrFun eh i
  unfold readTarget
  rw [Yi,Gi,Hi]
  have rp (z : Fin 6→ℝ) : row (taps (k x) i) z=mat (taps (k x)) z i := rfl
  fin_cases j
  · rw [rowRead,cut_power x r (m:=0) _ (by decide),ey,rp]
    have e := congrFun (read_one (k x)) i
    norm_num [target,gSc,hSc] at e ⊢
    exact e
  · rw [rowRead,cut_power x r (m:=1) _ (by decide),ey,rp]
    have e := congrFun (read_clock (k x)) i
    norm_num [target,gSc,hSc] at e ⊢
    exact e
  · rw [rowRead,cut_power x r (m:=2) _ (by decide),ey,rp]
    have e := congrFun (read_clock2 (k x)) i
    norm_num [target,gSc,hSc] at e ⊢
    exact e
  · rw [rowRead,cut_power x r (m:=3) _ (by decide),ey,rp]
    have e := congrFun (read_clock3 (k x)) i
    norm_num [target,gSc,hSc,lambdaH] at e ⊢
    linear_combination e
  · rw [rowRead,cut_power x r (m:=4) _ (by decide),ey,rp]
    have e := congrFun (read_clock4 (k x)) i
    norm_num [target,gSc,hSc,P_at_native] at e ⊢
    linear_combination e
  · rw [rowRead,cut_power x r (m:=5) _ (by decide),ey,rp]
    have e := congrFun (read_clock5 (k x) ek) i
    norm_num [target,gSc,hSc,C_at_native] at e ⊢
    linear_combination e
  · rw [rowRead,cut_G,eg,rp]
    simpa [target] using congrFun (read_head (k x)) i
  · rw [rowRead,cut_H,eh,rp]
    have e := congrFun (read_spread (k x) ek) i
    norm_num [target,Q_at_native] at e ⊢
    linear_combination e
  · rw [rowRead,cut_YH,ey,eh,rp]
    have e := congrFun (read_clockSpread (k x) ek) i
    norm_num [target,R_at_native] at e ⊢
    linear_combination e

def placeTaps {n : Nat} (_hn : n≤10) (w : Fin n→ℝ) (i : Fin 10) : ℝ :=
  if h : i.val<n then w ⟨i.val,h⟩ else 0

theorem place_read {n : Nat} (hn : n≤10) (u : Fin n→ℝ) (v : V10) :
    row (placeTaps hn u) v=row u (cut v hn) := by
  classical
  let j : Fin n→Fin 10 := Fin.castLE hn
  let S := Finset.univ.image j
  simp only [row_apply,dotProduct]
  calc
    _ = ∑ i ∈ S, placeTaps hn u i*v i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ h
      have e : ¬i.val<n := by
        intro Q
        exact h (Finset.mem_image.mpr ⟨⟨i.val,Q⟩,Finset.mem_univ _,Fin.ext rfl⟩)
      simp [placeTaps,e]
    _ = _ := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro i _
        simp [j,placeTaps,cut,i.isLt]
      · intro a _ b _ eq
        exact Fin.ext (congrArg (fun z : Fin 10=>z.val) eq)

open RKResearch.Certified.Graded.DIRK13Hermite.NativePrefix in
def literalReverse (K : ℝ) (u7 : Fin 7→ℝ) (u8 : Fin 8→ℝ) (u9 u10 : Fin 9→ℝ) : M10 :=
  fun i =>
    if q : i.val<6 then placeTaps (by decide) (taps K ⟨i.val,q⟩)
    else if i.val=6 then placeTaps (by decide) u7 else if i.val=7 then placeTaps (by decide) u8
    else if i.val=8 then placeTaps (by decide) u9 else placeTaps (by decide) u10

open RKResearch.Certified.Graded.DIRK13Hermite.NativePrefix in
theorem literalReverse_lower (K : ℝ) (u7 : Fin 7→ℝ) (u8 : Fin 8→ℝ) (u9 u10 : Fin 9→ℝ) :
    (literalReverse K u7 u8 u9 u10).IsLowerTriangular := by
  intro i j ij
  change i.val<j.val at ij
  unfold literalReverse
  split_ifs with I J L M
  · unfold placeTaps
    split_ifs with Q
    · exact taps_lower K (show (⟨i.val,I⟩ : Fin 6)<⟨j.val,Q⟩ from ij)
    · rfl
  · exact dite_eq_right (show ¬j.val<7 by omega)
  · exact dite_eq_right (show ¬j.val<8 by omega)
  · exact dite_eq_right (show ¬j.val<9 by omega)
  · exact dite_eq_right (show ¬j.val<9 by omega)

structure ActualReverseReads (x : V8) (r : Fin 4→ℝ) (T : M10) : Prop where
  triangular : T.IsLowerTriangular
  reads : ∀ (i : Fin 10) (j : Fin 9),
    mat T (actualFeature x r j.val) i=readTarget x r i j.val

/-- Every one of the ninety literal reverse reads on the ten causal
physical rows, with all amplitudes belonging to the common real root. -/
theorem actual_reverse_reads (x : V8) (S : SelectedRoot x) {r : Fin 4→ℝ}
    (R : TightDensityRoots r) : ∃ T : M10, ActualReverseReads x r T := by
  obtain ⟨t7,r7⟩ := actual_taps7 x S.inBox R (fun i=>readTarget x r 6 i.val)
  obtain ⟨t8,r8⟩ := actual_taps8 x S.inBox R (fun i=>readTarget x r 7 i.val)
  obtain ⟨t9,r9⟩ := actual_taps9 x S.inBox R (fun i=>readTarget x r 8 i.val)
  obtain ⟨t10,r10⟩ := actual_taps9 x S.inBox R (fun i=>readTarget x r 9 i.val)
  simp only [←row_sum_flip] at r7 r8 r9 r10
  have R7 := extend7 x S r t7 r7
  have R8 := extend8 x S r t8 r8
  refine ⟨literalReverse (k x) t7 t8 t9 t10, literalReverse_lower _ _ _ _ _,?_⟩
  intro i j
  change row (literalReverse (k x) t7 t8 t9 t10 i) (actualFeature x r j.val)=_
  unfold literalReverse
  split_ifs with A B C D
  · rw [place_read]
    exact old_six_target x r S ⟨i.val,A⟩ j
  · have e : i=(6:Fin 10) := Fin.ext B
    rw [place_read,e]
    exact R7 j
  · have e : i=(7:Fin 10) := Fin.ext C
    rw [place_read,e]
    exact R8 j
  · have e : i=(8:Fin 10) := Fin.ext D
    rw [place_read,e]
    exact r9 j
  · have e : i=(9:Fin 10) := Fin.ext (by have := i.isLt; omega)
    rw [place_read,e]
    exact r10 j

#print axioms actual_reverse_reads

end
end RKResearch.Certified.Graded.DIRK13Tail
