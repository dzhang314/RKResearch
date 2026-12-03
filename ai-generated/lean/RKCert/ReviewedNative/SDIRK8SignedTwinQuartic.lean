module

public import RKCert.ReviewedNative.SDIRK8SignedTwinReads

@[expose] public section
/-! The true signed quartic vanishes globally once the reverse prefix
consists of a sink, two distinct-clock sole-neighbors, and one further
row taking a nonzero feed from at least one of them. -/
namespace RKResearch.Certified.Graded.RearRead.TwinWindow
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g a c p q r : K}
variable {z u v k : Fin s}

theorem global_fourth (W : TwinWindow (reverseStep A g) z u v k a c p q r)
    (o : HasOrder 8 A b) (width : s≤10) (low : A.IsLowerTriangular) (nz : g≠0)
    (hd : ∀ l,A l l=g) (h0 : rearShift A g z=0) (bu : b u≠0) (bv : b v≠0) (bz : b z≠0)
    (ru : rearShift A g u≠0) (rv : rearShift A g v≠0) (rs : rearShift A g u≠rearShift A g v)
    (feed : q≠0 ∨ r≠0) : signedFourth A b g=0 := by
  let M:=reverseStep A g
  let H:=reverseMark A g
  let f:=rearShift A g
  let p2:=H (H b)-f u • H b
  let V : Fin 4→Fin s→K:=![b,H b,p2,M (M b)]
  let site:=twinSites z u v k
  have hb : cleanTest A 7 b:=clean_seed o (by decide)
  have hH : cleanTest A 6 (H b):=clean_mark g hb
  have qH : cleanTest A 5 (H (H b)):=clean_mark g hH
  have qM : cleanTest A 5 (M (M b)):=clean_step g (clean_step g hb)
  have qP : cleanTest A 5 p2:=by
    intro x hx
    change (H (H b)-f u • H b) ⬝ᵥ x=0
    rw [sub_dotProduct,smul_dotProduct]
    change row (H (H b)) x-f u*row (H b) x=0
    rw [qH x hx,cleanTest_mono (by decide : 5≤6) hH x hx,mul_zero,sub_zero]
  have paid (j : Fin 4) : cleanTest A 5 (V j):=by
    fin_cases j
    · exact cleanTest_mono (by decide : 5≤7) hb
    · exact cleanTest_mono (by decide : 5≤6) hH
    · exact qP
    · exact qM
  have hz (x : Fin s→K) : H x z=0 := by change f z*x z=0;rw [show f z=0 from h0,zero_mul]
  have pv (i : Fin s) : p2 i=(f i-f u)*f i*b i:=by
    change f i*(f i*b i)-f u*(f i*b i)=_
    ring
  have pz : p2 z=0:=by rw [pv,show f z=0 from h0,mul_zero,zero_mul]
  have pu : p2 u=0:=by rw [pv,sub_self,zero_mul,zero_mul]
  have mz : M (M b) z=0:=W.at0 _
  have mu : M (M b) u=0:=by rw [W.left,W.at0,mul_zero]
  have mv : M (M b) v=0:=by rw [W.right,W.at0,mul_zero]
  have piv (j : Fin 4) : V j (site j)≠0:=by
    fin_cases j
    · exact bz
    · exact mul_ne_zero ru bu
    · exact (pv v).trans_ne (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (Ne.symm rs)) rv) bv)
    · exact W.active_pivot h0 ru rv rs bu bv feed
        (actual_first_signed o width low g nz hd) (actual_signed_cubic o width low g nz hd)
  have tri (j : Fin 4) : Before site j (V j):=by
    intro i lt
    fin_cases j <;> fin_cases i <;> first
      | exact (not_lt_of_ge (by decide) lt).elim
      | exact hz b
      | exact pz
      | exact pu
      | exact mz
      | exact mu
      | exact mv
  apply detect_signed_four o width low g nz hd W.prefix V paid piv tri (fourth_paid o g)
  have gate (i : Fin s) (e : i=z ∨ i=u ∨ i=v ∨ i=k) : signedFourth A b g i=0 := by
    rcases e with rfl|rfl|rfl|rfl <;>
      simp only [signedFourth,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,W.fourth,W.left,W.right,
        W.at0,mark_at,mul_zero,add_zero,sub_zero]
  intro j
  fin_cases j
  · exact gate z (Or.inl rfl)
  · exact gate u (Or.inr (Or.inl rfl))
  · exact gate v (Or.inr (Or.inr (Or.inl rfl)))
  · exact gate k (Or.inr (Or.inr (Or.inr rfl)))

end RKResearch.Certified.Graded.RearRead.TwinWindow
