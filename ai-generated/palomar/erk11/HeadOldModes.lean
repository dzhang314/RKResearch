module

public import HeadDecoderReads
public import LiteralHighFlow
public import HighInduction
public import NativeOrdinaryAssembly

@[expose] public section

namespace ERKPhysical.HeadBasis
open ERKEndpoint ERKEndpoint.Reviewed ERK11HeadNumerators ClockMesh NativeScalar FinalQuadratic
open ERKPhysical.PrefixRank Cards Finset
open scoped Matrix
set_option maxRecDepth 140000
set_option maxHeartbeats 0

noncomputable def highC (i : Nat) := clock (highAt i)
noncomputable def highH (i : Nat) := oldH (highAt i)
noncomputable def highL (i : Nat) := Lread (ratioRead i)
noncomputable def highLd (i : Nat) := Lprime (ratioRead i)
noncomputable def amplitude (t : Tree) := h*lowAmplitude t
noncomputable def ownRead (i : Nat) (t : Tree) :=
  (t.order:ℝ)*h*(∑ j∈range 7,BReal j (ratioRead i)*fLow t j)
noncomputable def derivRead (i : Nat) (t : Tree) :=
  (t.order:ℝ)*(∑ j∈range 7,DReal j (ratioRead i)*fLow t j)

private theorem finiteSumR (n : Nat) (f : Nat→ℝ) :
    ERK11HeadNumerators.rsum n f=∑ j∈range n,f j := by
  induction n with
  | zero=>simp [ERK11HeadNumerators.rsum]
  | succ n ih=>rw [ERK11HeadNumerators.rsum,ih,Finset.sum_range_succ]

private theorem finiteSumG (n : Nat) (f : Nat→ℝ) :
    ERK11PrefixRank.sumN n f=∑ j∈range n,f j := by
  induction n with
  | zero=>simp [ERK11PrefixRank.sumN]
  | succ n ih=>rw [ERK11PrefixRank.sumN,ih,Finset.sum_range_succ]

private theorem nFactors (x : ℝ) (t : Tree) : x^t.order=x*x^(t.order-1) := by
  have h := t.order_pos
  calc
    _=x^(t.order-1+1) := by congr 1;omega
    _=_ := pow_succ' _ _

private theorem ownDecl (i : Nat) (hi : i < 7) (t : Tree) (ht : t.order ≤ 5) :
    ownRead i t=(highC i)^t.order+h*highL i*lowAmplitude t := by
  have e := actualDecoderRead t ht (ratioRead i)
  rw [finiteSumR] at e
  unfold ownRead highL highC
  rw [show clock (highAt i)=h*ratioRead i from highClockBinding i hi,
    mul_pow,nFactors h t,show (t.order:ℝ)*h=h*(t.order:ℝ) by ring,mul_assoc,e]
  ring

private theorem derivDecl (i : Nat) (hi : i < 7) (t : Tree) (ht : t.order ≤ 5) :
    derivRead i t=(t.order:ℝ)*(highC i)^(t.order-1)+highLd i*lowAmplitude t := by
  unfold derivRead highLd highC
  rw [←finiteSumR,
    actualDecoderDerivative t ht,show clock (highAt i)=h*ratioRead i from highClockBinding i hi,
    mul_pow,mul_assoc]

private theorem high_mode_all (i : Nat) (hi : i < 7) (t : Tree) (ht:t.order ≤ 5) :
    highPrimitive i t=(highC i)^t.order+amplitude t*highH i := by
  have flow (j : Nat) (hj:j < 7) (s : Tree) (_ : s.order ≤ 5) :
      highPrimitive j s=ownRead j s+ERK11PrefixRank.sumN j (fun k=>
        tap j k*((s.order:ℝ)*Tree.profile (highPrimitive k) s-derivRead k s)) := by
    rw [finiteSumG]
    exact literalHighFlow j hj s
  have drv (j : Nat) (hj:j < 7) :
      ERK11PrefixRank.sumN j (fun k=>tap j k*highLd k)=h*(highL j-highH j) := by
    rw [finiteSumG]
    unfold highLd highL highH
    rw [highAt_eq (⟨j,hj⟩:Fin 7)]
    exact highLeakageDriven ⟨j,hj⟩
  have m := ERK11HighInduction.full_high_one_mode 7 highPrimitive highC highL highLd highH tap
    h (fun n:Nat=>(n:ℝ)) lowAmplitude ownRead derivRead lowAmplitude_small flow ownDecl derivDecl drv i hi t ht
  rw [m,amplitude]
  ring

private theorem cLowScaled : clock 6=h*W := by
  rw [clock,literalSeventhClock]
  have hu : W≠0:=ne_of_gt sourceW_bounds.1
  have q : h=v oneThirdAddr/W :=
    (divRep (immediate _) (immediate _)) _ scale_gate
  have z : v oneThirdAddr=(1:ℝ)/3 := by simpa only [Int.cast_one, Nat.cast_ofNat] using (literal_rep 1 3) oneThirdAddr (by decide +kernel)
  rw [q,z]
  field_simp [hu]

private theorem originMode (t : Tree) :
    incoming A 0 (toRK t)=clock 0^t.order+amplitude t*oldH 0 := by
  have hA (j:Fin 17) : A 0 j=0 := strict (Fin.zero_le j)
  have z : clock 0=0 := literalInitialClock
  have zg : oldH 0=0 := by
    unfold oldH baseH
    rw [literalInitialClock,Leak.actualG_at_zero]
    norm_num
  have hn:=t.order_pos
  simp [incoming,Matrix.mulVec_apply_eq_sum,hA,z,zg,ne_of_gt hn]

private theorem atLw : valP W Lw=48*Lread W := by
  norm_num [Lw,val_sum,val_mul,val_power,valP,ERK11HeadNumerators.rsum,Ldata,
    Lread,Lstar,ev,arReal,W] <;> ring

private theorem seventhModel (t : Tree) (ht : t.order ≤ 5) :
    incoming A (6:Fin 17) (toRK t)=clock 6^t.order+amplitude t*oldH 6 := by
  let u := (.graft .leaf t : Tree)
  have hu : u.order=t.order+1 := by simp [u,Tree.order,Nat.add_comm]
  have su : u.order-1=t.order := by omega
  have j6 : pIndex 6=(6:Fin 17) := by decide
  have hx : incoming A (6:Fin 17) (toRK t)=ERKEndpoint.Reviewed.norm A (toRK u) (pIndex 6) := by
    have q:=profile_eq A (6:Fin 17) u
    simpa [u,Tree.profile,j6] using q
  have hn := literalLowProfile u 6 (by decide)
  rw [su] at hn
  have dx : valP W (power (mul [0,1] dA) (u.order-1))=(W*denA)^t.order := by
    rw [val_power,val_mul,su]
    simp [valP,denA]
  have e : (h/denA)^t.order*(W*denA)^t.order=clock 6^t.order := by
    rw [cLowScaled,←mul_pow]
    congr 1
    field_simp [denA_NZ] <;> ring
  rw [hx,hn]
  by_cases n5 : t.order=5
  · have hE := checked_seventh_six W u (by omega)
    rw [lastErr,val_sub,dx,atLw] at hE
    have eq : valP W (profileNum u 6)=(W*denA)^t.order+Lread W*eNumerator t := by
      unfold eNumerator
      change valP W (profileNum u 6)=(W*denA)^t.order+Lread W*valP W (Eerror u)
      nlinarith only [hE]
    have hh : oldH 6=Lread W := by
      unfold oldH baseH
      rw [literalSeventhClock,G_at_anchor]
      norm_num [W]
    rw [eq,mul_add,e,hh,amplitude,lowAmplitude,localAmplitude,if_pos n5,n5,div_pow]
    norm_num [pow_succ] <;> ring
  · have E := checked_seventh_small W u (by omega)
    rw [lastErr,val_sub,dx] at E
    rw [sub_eq_zero.mp E,e,amplitude,lowAmplitude_small t (by omega),mul_zero,zero_mul,add_zero]

/-- Literal old receiver mode before adding the x/y clones. This first
fourteen bank includes origin, the revised seventh row, seven sources,
and no accidental promise on any rough stage. -/
theorem nativeBeforeClones (t : Tree) (ht : t.order ≤ 5) (i : Fin 17)
    (hact : eligible i) (hi : i.val < 14) :
    incoming A i (toRK t)=clock i^t.order+amplitude t*oldH i := by
  unfold eligible at hact
  by_cases h0 : i=(0:Fin 17)
  · subst i
    exact originMode t
  by_cases h6 : i=(6:Fin 17)
  · subst i
    exact seventhModel t ht
  have j7 : 7 ≤ i.val := by
    have k0 : i.val≠0 := fun h=>h0 (Fin.ext h)
    have k6 : i.val≠6 := fun h=>h6 (Fin.ext h)
    omega
  let j := i.val-7
  have hj : j < 7 := by omega
  have jp : highAt j=i := by
    apply Fin.ext
    change (j+7)%17=i.val
    have xx : j+7=i.val := by omega
    rw [xx,Nat.mod_eq_of_lt i.isLt]
  have hh := high_mode_all j hj t ht
  unfold highPrimitive highC highH at hh
  rw [jp] at hh
  exact hh

#print axioms nativeBeforeClones
end ERKPhysical.HeadBasis
