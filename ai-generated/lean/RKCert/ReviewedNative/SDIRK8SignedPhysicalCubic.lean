module

public import RKCert.ReviewedNative.SDIRK8TerminalNeighbors
public import RKCert.ReviewedNative.SDIRK8SignedShiftedCubic
public import RKCert.ReviewedNative.NonsingularEightCubicDefectRank

@[expose] public section
/-! A physical cubic identity from the actual original sink and any
one of its sole-neighbors. The unnormalized signed input is b; other
individual weights may vanish. -/
namespace RKResearch.Certified.Graded.RearRead
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

omit [CharZero K] in
theorem strict_at_sink {t : Fin s} (term : Sink A t) (g : K) (hd : A t t=g) (x : Fin s→K) :
    reverseStep A g x t=0 := by rw [step_at,sink_read term g hd,sub_self]

omit [CharZero K] in
theorem strict_at_neighbor {t j : Fin s} (one : OnlyTo A t j) (g : K) (hd : A j j=g)
    (x : Fin s→K) : reverseStep A g x j=A t j*x t := by
  rw [step_at,out_read one g hd]
  ring

omit [CharZero K] in
theorem second_at_sink {t : Fin s} (term : Sink A t) (g : K) (hd : A t t=g)
    (clock : nodes A t=1-g) : signedSecond A b t=g^2*b t := by
  change 2*(reverseStep A 0 (reverseMark A 0 b) t)-reverseMark A 0 (reverseMark A 0 b) t=_
  simp only [step_at,sink_read term g hd,mark_at,clock]
  ring

theorem actual_signed_cubic_at_terminal (o : HasOrder 8 A b) (width : s≤10)
    (low : A.IsLowerTriangular) (g : K) (nz : g≠0) (hd : ∀ i,A i i=g)
    {t j : Fin s} (term : Sink A t) (one : OnlyTo A t j) : signedThird A b g=0 := by
  obtain ⟨bt,ct⟩:=sink_data o width low g nz hd term
  obtain ⟨d,nd,c⟩:=shifted_paid o g
  let M:=reverseStep A g
  let H:=reverseMark A g
  let q:=signedSecond A b
  have zero (x : Fin s→K) : M x t=0:=strict_at_sink term g (hd _) x
  have oneTap (x : Fin s→K) : M x j=A t j*x t:=strict_at_neighbor one g (hd _) x
  have h0 (x : Fin s→K) : H x t=0 := by
    change (1-g-nodes A t)*x t=0
    rw [ct,sub_self,zero_mul]
  have qt : q t≠0:=(second_at_sink term g (hd _) ct).trans_ne (mul_ne_zero (pow_ne_zero _ nz) bt)
  have qj : M q j≠0:=(oneTap q).trans_ne (mul_ne_zero one.2.1 qt)
  have cap:=(rank_eight_silent o width low (fun i=>(hd i).trans_ne nz)).2.2.1
  apply zero_from_two_reads cap d nd c qt (zero q) qj
  · change 2*M (H (H b)) t-M (M (H b)) t-H (M (H b)) t=0
    rw [zero,zero,h0]
    ring
  · change 2*M (H (H b)) j-M (M (H b)) j-(1-g-nodes A j)*M (H b) j=0
    rw [oneTap,oneTap,oneTap,h0,zero,h0]
    ring

omit [CharZero K] in
/-- In every saturated chronological tableau with at least two physical
rows the last row is the unique sink and the penultimate one has this
sole strict receiver. Thus the signed cubic law is unconditional here. -/
theorem last_pair {n : ℕ} {A : Matrix (Fin (n+2)) (Fin (n+2)) K} {b : Fin (n+2)→K}
    (o : HasOrder 8 A b) (width : n+2≤10) (low : A.IsLowerTriangular) (g : K) (nz : g≠0)
    (hd : ∀ i,A i i=g) : Sink A (Fin.last (n+1)) ∧
    OnlyTo A (Fin.last (n+1)) (Fin.last n).castSucc := by
  let t : Fin (n+2):=Fin.last (n+1)
  let j : Fin (n+2):=(Fin.last n).castSucc
  have tv : t.val=n+1:=rfl
  have jv : j.val=n:=rfl
  have dif : j≠t:=fun e=>by have h:=congrArg Fin.val e;omega
  have ts : Sink A t:=by
    intro i ne
    have di : i.val≠t.val:=fun e=>ne (Fin.ext e)
    exact low (by change i.val<t.val;have hi:=i.isLt;omega)
  have other (i : Fin (n+2)) (a : i≠j) (d : i≠t) : A i j=0:=by
    have ni : i.val≠j.val:=fun e=>a (Fin.ext e)
    have nt : i.val≠t.val:=fun e=>d (Fin.ext e)
    exact low (by change i.val<j.val;have hi:=i.isLt;omega)
  refine ⟨ts,dif,?_,other⟩
  intro z
  have js : Sink A j:=by
    intro i ne
    by_cases e : i=t
    · simpa only [e] using z
    · exact other i ne e
  exact dif (sinks_unique o width low g nz hd js ts)

theorem actual_signed_cubic {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}
    (o : HasOrder 8 A b) (width : s≤10) (low : A.IsLowerTriangular)
    (g : K) (nz : g≠0) (hd : ∀ i,A i i=g) : signedThird A b g=0 := by
  have h := parityCensus_le_finrank o low (fun i=>(hd i).trans_ne nz) 6 (by decide)
  have upper : Module.finrank K (treeSpace A 6)≤s:=by
    simpa only [Module.finrank_fin_fun] using Submodule.finrank_le (treeSpace A 6)
  change 10≤Module.finrank K (treeSpace A 6) at h
  obtain ⟨n,rfl⟩ : ∃ n,s=n+2:=⟨s-2,by omega⟩
  obtain ⟨term,one⟩:=last_pair o width low g nz hd
  exact actual_signed_cubic_at_terminal o width low g nz hd term one

end RKResearch.Certified.Graded.RearRead
