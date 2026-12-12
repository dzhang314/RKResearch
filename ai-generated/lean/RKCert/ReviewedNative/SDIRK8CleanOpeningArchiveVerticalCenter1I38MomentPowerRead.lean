module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38MomentLegGrading
import Mathlib.Tactic.Ring

@[expose] public section

/-! A common (rear-puncture degree, diagonal degree) grid for the
literal 2×2 moment tables. Its weights are small affine integer
pairs in the clean opening. Large time coefficients are separate. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open IntegralWord ArchiveQ0
open scoped BigOperators

variable {R : Type*} [CommRing R]

def i38MomentKernelPair (kind : MomentSlot) (i j : Fin 4) : ℤ×ℤ :=
  let M:=(mass (i.val+j.val+1):ℤ)
  let N:=(mass ((i.val+1)+j.val+1):ℤ)
  match kind with
  | .mass=> (M,0)
  | .clock=> (((i.val+1:ℕ):ℤ)*N,0)
  | .strict=> (N,-M)

private theorem i38_kernel_pair_read (g : R) (kind : MomentSlot) (i j : Fin 4) :
    historicalKernel g kind i j=
      ((i38MomentKernelPair kind i j).1:R)+((i38MomentKernelPair kind i j).2:R)*g := by
  cases kind <;> simp [historicalKernel,i38MomentKernelPair] <;> ring

def i38KernelPowerWeight (kind : MomentSlot) (i j : Fin 4) (d : ℕ) (k : Fin 8) : ℤ :=
  let c:=i38MomentKernelPair kind i j
  (if k.val=d then c.1 else 0)+(if k.val=d+1 then c.2 else 0)

def i38MomentWeightInt (kind : MomentSlot) (wf wr rear front : Bool)
    (r : Fin 4) (k : Fin 8) : ℤ×ℤ :=
  let b (i j : Fin 4):=i38RearLegTable wr rear j r*
    i38KernelPowerWeight kind i j (i38LegPower front i+i38LegPower rear j) k
  (∑ j : Fin 4,∑ i : Fin 4,(i38CleanLegTable wf front i).1*b i j,
    ∑ j : Fin 4,∑ i : Fin 4,(i38CleanLegTable wf front i).2*b i j)

def i38MomentAffineRead (u : R) (p : ℤ×ℤ) : R := (p.1:R)+(p.2:R)*u

def i38SeparatedMoment (g u y : R) (kind : MomentSlot) (wf wr rear front : Bool) : R :=
  ∑ r : Fin 4,∑ k : Fin 8,
    i38MomentAffineRead u (i38MomentWeightInt kind wf wr rear front r k)*y^r.val*g^k.val

private theorem i38_affine_bank_read (u : R) (kind : MomentSlot) (wf wr rear front : Bool)
    (r : Fin 4) (k : Fin 8) :
    i38MomentAffineRead u (i38MomentWeightInt kind wf wr rear front r k)=
      ∑ j : Fin 4,∑ i : Fin 4,i38CleanLegWeight u wf front i*
        ((i38RearLegTable wr rear j r:R)*
          (i38KernelPowerWeight kind i j (i38LegPower front i+i38LegPower rear j) k:R)) := by
  simp only [i38MomentAffineRead,i38MomentWeightInt,i38CleanLegWeight,
    Int.cast_sum,Int.cast_mul,Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem i38_power_pick (g c : R) (d : ℕ) (hd : d < 8) :
    (∑ k : Fin 8,(if k.val=d then c else 0)*g^k.val)=c*g^d := by
  rw [Finset.sum_eq_single (⟨d,hd⟩:Fin 8)]
  · simp
  · intro k _ hk
    have hn : k.val≠d := fun h=>hk (Fin.ext h)
    simp [hn]
  · simp

private theorem i38_power_weight_read (g : R) (kind : MomentSlot) (i j : Fin 4)
    (d : ℕ) (hd : d < 8) (hd' : d+1 < 8) :
    (∑ k : Fin 8,(i38KernelPowerWeight kind i j d k:R)*g^k.val)=
      ((i38MomentKernelPair kind i j).1:R)*g^d+
        ((i38MomentKernelPair kind i j).2:R)*g^(d+1) := by
  have cast (k : Fin 8) (n : ℕ) (c : ℤ) :
      ((if k.val=n then c else 0:ℤ):R)=(if k.val=n then (c:R) else 0) := by
    by_cases h : k.val=n <;> simp [h]
  simp only [i38KernelPowerWeight,Int.cast_add,cast,add_mul,Finset.sum_add_distrib,
    i38_power_pick g _ d hd,i38_power_pick g _ (d+1) hd']

private theorem i38_rear_weight_sum (y : R) (w rear : Bool) (j : Fin 4) :
    i38RearLegWeight y w rear j=
      ∑ r : Fin 4,(i38RearLegTable w rear j r:R)*y^r.val := by
  simp [i38RearLegWeight,Fin.sum_univ_succ] <;> ring

private theorem i38_leg_power_le (b : Bool) (i : Fin 4) : i38LegPower b i≤3 := by
  cases b <;> simp [i38LegPower] <;> omega

private theorem i38_sum_swap_four (F : Fin 4→Fin 8→Fin 4→Fin 4→R) :
    (∑ r,∑ k,∑ j,∑ i,F r k j i)=∑ j,∑ i,∑ r,∑ k,F r k j i := by
  calc
    _=∑ r,∑ j,∑ i,∑ k,F r k j i := by
      apply Finset.sum_congr rfl
      intro r _
      calc
        _=∑ j,∑ k,∑ i,F r k j i := Finset.sum_comm
        _=_ := Finset.sum_congr rfl (fun _ _=>Finset.sum_comm)
    _=∑ j,∑ r,∑ i,∑ k,F r k j i := Finset.sum_comm
    _=_ := Finset.sum_congr rfl (fun _ _=>Finset.sum_comm)

private theorem i38_stock_table_sum (g u v : R) (kind : MomentSlot) (wf wr rear front : Bool) :
    a01PairTable g (historicalWord kind) (i38StockLeg g u wf) (i38StockLeg g v wr) rear front=
      ∑ j : Fin 4,∑ i : Fin 4,
        i38StockLeg g v wr rear j*i38StockLeg g u wf front i*historicalKernel g kind i j := by
  rw [historical_kernel_word]
  simp [a01PairTable,a01FrontMoment,dotFour,Fin.sum_univ_succ] <;> ring

theorem i38_separated_moment_read (g u y : R) (clean : u^2=1+2*u)
    (kind : MomentSlot) (wf wr rear front : Bool) :
    i38SeparatedMoment g u y kind wf wr rear front=
      a01PairTable g (historicalWord kind) (i38StockLeg g u wf) (i38StockLeg g (1+y) wr) rear front := by
  simp only [i38SeparatedMoment,i38_affine_bank_read,Finset.sum_mul]
  rw [i38_sum_swap_four,i38_stock_table_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  let F:=i38CleanLegWeight u wf front i
  let d:=i38LegPower front i+i38LegPower rear j
  let A:=(i38MomentKernelPair kind i j).1
  let B:=(i38MomentKernelPair kind i j).2
  let D:= (A:R)*g^d+(B:R)*g^(d+1)
  have p:=i38_leg_power_le front i
  have q:=i38_leg_power_le rear j
  have d₀ : d < 8 := by dsimp only [d]; omega
  have d₁ : d+1 < 8 := by dsimp only [d]; omega
  have s (r : Fin 4) :
      (∑ k : Fin 8,F*((i38RearLegTable wr rear j r:R)*
          (i38KernelPowerWeight kind i j d k:R))*y^r.val*g^k.val)=
        (F*((i38RearLegTable wr rear j r:R)*y^r.val))*D := by
    calc
      _=(F*((i38RearLegTable wr rear j r:R)*y^r.val))*
          (∑ k : Fin 8,(i38KernelPowerWeight kind i j d k:R)*g^k.val) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _=_ := by rw [i38_power_weight_read g kind i j d d₀ d₁]
  change (∑ r : Fin 4,∑ k : Fin 8,
      F*((i38RearLegTable wr rear j r:R)*(i38KernelPowerWeight kind i j d k:R))*y^r.val*g^k.val)=_
  simp only [s]
  rw [←Finset.sum_mul,←Finset.mul_sum,←i38_rear_weight_sum,
    i38_clean_leg_weight_read g u clean,i38_rear_leg_weight_read,i38_kernel_pair_read]
  simp only [F,D,A,B,d,pow_add,pow_succ]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
