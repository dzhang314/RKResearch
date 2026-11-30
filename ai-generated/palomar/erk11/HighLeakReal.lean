module

public import HeadNormalizationScaleCode
public import HighClockTaps
public import SquarePhysicalAdapter

@[expose] public section

namespace ERKPhysical.ClockMesh
open Cards FinalQuadratic Leak Finset ERKShort Polynomial
open scoped Matrix
set_option maxRecDepth 125000
set_option maxHeartbeats 0

noncomputable def Lread (x : ℝ) := ev arReal x (Lstar arReal (v wAddr))
noncomputable def Lprime (x : ℝ) := ev arReal x (derivRef arReal (Lstar arReal (v wAddr)))

private theorem LstarRep :
    RList (Lstar arRef (some wAddr)) (Lstar arReal (v wAddr)) := by
  exact .cons (literal_rep 0 1) (.cons (literal_rep 0 1)
    (.cons (mul_rep (literal_rep 5 4) (immediate wAddr))
      (.cons (mul_rep (by simpa [arRef,arReal] using literal_rep (-5) 12)
        (add_rep (mul_rep (literal_rep 3 1) (immediate wAddr)) (literal_rep 2 1)))
        (.cons (mul_rep (literal_rep 5 16) (add_rep (immediate wAddr) (literal_rep 3 1)))
          (.cons (by simpa [arRef,arReal] using literal_rep (-1) 4) .nil)))))

private theorem idxRep {x : List Ref} {y : List ℝ} (h : RList x y) (k : Nat) :
    RList ((x.zipIdx k).map fun (a,i)=>arRef.mul (arRef.lit i 1) a)
      ((y.zipIdx k).map fun (a,i)=>arReal.mul (arReal.lit i 1) a) := by
  induction h generalizing k with
  | nil=>exact .nil
  | cons a _ ih=>
    exact .cons (mul_rep (literal_rep (k:Int) 1) a) (ih (k+1))

private theorem derivListRep {x : List Ref} {y : List ℝ} (h : RList x y) :
    RList (derivRef arRef x) (derivRef arReal y) := by
  cases h with
  | nil=>exact .nil
  | cons _ t=>exact idxRep t 1

theorem LreadActual (i : Nat) (hi : i < 7) : v (Lreads[i]!)=Lread (ratioRead i) := by
  have h := evRep (immediate (ratioIds[i]!)) LstarRep
  rw [leakCoefficientCode.1] at h
  exact h _ (_root_.of_decide_eq_true (memberTrue leakageReadCode hi))

theorem LprimeActual (i : Nat) (hi : i < 7) : v (dLreads[i]!)=Lprime (ratioRead i) := by
  have h := derivListRep LstarRep
  rw [leakCoefficientCode.1,leakCoefficientCode.2] at h
  have h := evRep (immediate (ratioIds[i]!)) h
  exact h _ (_root_.of_decide_eq_true (memberTrue leakageDerivCode hi))

private theorem highGRep (i : Nat) :
    Represents (evaluatedG i)
      (Gpoly.eval (v (XIds[i]!)) + if i=5 then v 6 else if i=6 then -v 6 else 0) := by
  have h := evRep (immediate (XIds[i]!)) (dataRep gIds)
  rw [ev_is_eval] at h
  have ht : Represents (ev arRef (some XIds[i]!) (gIds.map some)) (Gpoly.eval (v (XIds[i]!))) := h
  by_cases hu : i=5
  · simpa [evaluatedG,hu] using add_rep ht (immediate 6)
  by_cases hv : i=6
  · simpa [evaluatedG,hu,hv,sub_eq_add_neg] using subRep ht (immediate 6)
  · simpa [evaluatedG,hu,hv] using ht

theorem highGActual (i : Fin 7) : v (Greads[i.val]!)=oldH (highIndex i) := by
  have h := highGRep i.val _ (_root_.of_decide_eq_true (memberTrue physicalGReadCode i.isLt))
  have eu : highIndex i=(12:Fin 17) ↔ i.val=5 := by
    constructor
    · intro eq
      have j := congrArg (fun k:Fin 17=>k.val) eq
      change i.val+7=12 at j
      omega
    · intro eq
      exact Fin.ext (by change i.val+7=12;omega)
  have ev : highIndex i=(13:Fin 17) ↔ i.val=6 := by
    constructor
    · intro eq
      have j := congrArg (fun k:Fin 17=>k.val) eq
      change i.val+7=13 at j
      omega
    · intro eq
      exact Fin.ext (by change i.val+7=13;omega)
  simp only [oldH,baseH,literalHighClock,eu,ev]
  exact h

private theorem denPrime : Lprime (ratioRead 0)≠0 := by
  rw [←LprimeActual 0 (by decide)]
  exact nz_sound scaleNormalization.2.2

private theorem mapR (ns : List Nat) (f : Nat→Ref) (g : Nat→ℝ)
    (h : ∀ k∈ns,Represents (f k) (g k)) : RList (ns.map f) (ns.map g) := by
  induction ns with
  | nil=>exact .nil
  | cons a ns ih=>exact .cons (h a (by simp)) (ih (fun k hk=>h k (by simp [hk])))

private theorem accumR {a : Ref} {b : ℝ} {ls : List Ref} {rs : List ℝ}
    (h : Represents a b) (r : RList ls rs) :
    Represents (accum arRef a ls) (accum arReal b rs) := by
  induction r generalizing a b with
  | nil=>exact h
  | cons hv _ ih=>exact ih (add_rep h hv)

private theorem accum_sum (s : ℝ) (ls : List ℝ) : accum arReal s ls=s+ls.sum := by
  induction ls generalizing s with
  | nil=>simp [accum]
  | cons a ls ih=>
    change accum arReal (s+a) ls=s+(a+ls.sum)
    rw [ih,add_assoc]

private theorem listRangeSum (n : Nat) (f : Nat→ℝ) :
    ((List.range n).map f).sum=∑ i∈range n,f i := by
  have h : (List.range n).toFinset=range n := by ext j; simp
  simpa only [h] using (List.sum_toFinset f (List.nodup_range (n:=n))).symm

private theorem refDriven (i : Nat) :
    Represents (firstHighTap i)
      ((v scaleAddr*(v (Lreads[i]!)-v (Greads[i]!))-
        ∑ j∈range (i-1),tap i (j+1)*v (dLreads[j+1]!))/v (dLreads[0]!)) := by
  have hz : Represents (some zeroAddr) (0:ℝ) := by
    have h : v zeroAddr=0 := zero_V
    rw [←h]
    exact immediate _
  have bits : RList
      ((List.range (i-1)).map fun j=>
        arRef.mul (some (idsA[i+7]!)[j+8]!) (oldPrimeAt (j+1)))
      ((List.range (i-1)).map fun j=>tap i (j+1)*v (dLreads[j+1]!)) :=
    mapR _ _ _ (fun j _=>mul_rep (immediate _) (immediate _))
  have f := accumR hz bits
  rw [accum_sum,zero_add,listRangeSum] at f
  exact divRep (subRep (mul_rep (immediate _) (subRep (immediate _) (immediate _))) f) (immediate _)

private theorem firstHighSource :
    Lread (ratioRead 0)=oldH (highIndex (0:Fin 7)) := by
  have hr := physical_constraints (0:Fin 8)
  have h := subRep (immediate (Greads[0]!)) (immediate (Lreads[0]!)) _ firstHighAddress
  change v (shortOut[0]!)=0 at hr
  have hg : v (Greads[0]!)=oldH (highIndex (0:Fin 7)) := highGActual 0
  rw [hr,LreadActual 0 (by decide),hg] at h
  linarith only [h]

/-- Exact old-source drive at each genuine high receiver, including the
first root gate and both opposite leakage coordinates. -/
theorem highLeakageDriven (i : Fin 7) :
    (∑ j∈range i.val,tap i.val j*Lprime (ratioRead j))=
      v scaleAddr*(Lread (ratioRead i.val)-oldH (highIndex i)) := by
  obtain ⟨i,hi⟩:=i
  cases i with
  | zero =>
    change (∑ j∈range 0,tap 0 j*Lprime (ratioRead j))=
      v scaleAddr*(Lread (ratioRead 0)-oldH (highIndex (0:Fin 7)))
    rw [sum_range_zero,firstHighSource,sub_self,mul_zero]
  | succ k =>
    let i := k+1
    have h := _root_.of_decide_eq_true (memberTrue allDrivenTaps (j:=k) (by omega))
    have raw := refDriven i _ h
    have tap0 : tap i 0=(v scaleAddr*(Lread (ratioRead i)-oldH (highIndex ⟨i,hi⟩))-
        ∑ j∈range k,tap i (j+1)*Lprime (ratioRead (j+1)))/Lprime (ratioRead 0) := by
      rw [LreadActual i hi,LprimeActual 0 (by decide)] at raw
      have hg : v (Greads[i]!)=oldH (highIndex ⟨i,hi⟩) := highGActual ⟨i,hi⟩
      rw [hg] at raw
      have ks : i-1=k := by rfl
      rw [ks] at raw
      have evals :
          (∑ j∈range k,tap i (j+1)*v (dLreads[j+1]!))=
              ∑ j∈range k,tap i (j+1)*Lprime (ratioRead (j+1)) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hm : k+1<7 := hi
        rw [LprimeActual (j+1) (by have hlt := mem_range.mp hj;omega)]
      rw [evals] at raw
      exact raw
    let f := fun j=>tap i j*Lprime (ratioRead j)
    change (∑ j∈range (k+1),f j)=_
    rw [sum_range_succ' f k]
    change (∑ j∈range k,tap i (j+1)*Lprime (ratioRead (j+1)))+
      tap i 0*Lprime (ratioRead 0)=_
    rw [tap0]
    field_simp [denPrime] <;> ring

private theorem ev_mulList (c x : ℝ) (ls : List ℝ) :
    ev arReal x (ls.map fun a=>a*c)=c*ev arReal x ls := by
  induction ls with
  | nil=>simp [ev,arReal]
  | cons a ls ih=>
    change a*c+x*ev arReal x (ls.map fun b=>b*c)=c*(a+x*ev arReal x ls)
    rw [ih]
    ring

private theorem scaleRegs (ids : List Nat) (r : Nat) :
    RList (ids.map fun a=>arRef.mul (some a) (some r))
      ((ids.map v).map fun a=>a*v r) := by
  induction ids with
  | nil=>exact .nil
  | cons a ids ih=>exact .cons (mul_rep (immediate _) (immediate _)) ih

private theorem readList (ids : List Nat) (xs : List ℝ) (h : RList (ids.map some) xs) :
    ids.map v=xs := by
  induction ids generalizing xs with
  | nil=>cases h; rfl
  | cons a ids ih=>
    cases h with
    | cons r t=>rw [List.map_cons,r a rfl,ih _ t]

/-- The actual signed leakage polynomial uses the precise low anchor
normalization, not merely the right Jacobi line. -/
theorem G_at_anchor : Gpoly.eval ((1:ℝ)/3)=Lread (v wAddr) := by
  have h := scaleRegs unscaledIDs leakScale
  rw [normalizedCoefficientCode] at h
  have l := readList _ _ h
  have z : v oneThirdAddr=(1:ℝ)/3 := by simpa only [Int.cast_one, Nat.cast_ofNat] using (literal_rep 1 3) oneThirdAddr (by decide +kernel)
  have n := evRep (immediate oneThirdAddr) (dataRep unscaledIDs) _ normalizationOperands.2.1
  rw [z] at n
  have q := evRep (immediate wAddr) LstarRep
  rw [leakCoefficientCode.1] at q
  have h93 : v 93=Lread (v wAddr) := q _ normalizationOperands.2.2
  have s : v leakScale=v 93/v 103 :=
    divRep (immediate _) (immediate _) _ scaleNormalization.1
  have nz : v 103≠0 := nz_sound scaleNormalization.2.1
  rw [Gpoly,l,←ev_is_eval,ev_mulList,←n,s,h93]
  field_simp [nz]

#print axioms highGActual
#print axioms highLeakageDriven
#print axioms G_at_anchor
end ERKPhysical.ClockMesh
