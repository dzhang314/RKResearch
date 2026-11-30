module

public import D13TailPolynomial

@[expose] public section

namespace RKResearch.Certified.Graded.DIRK13Tail

open D13RationalRoot
open RKResearch.Certified.Graded.DIRK13Density
open scoped Matrix
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def cut {n : Nat} (v : Fin 10→ℝ) (hn : n≤10) : Fin n→ℝ := fun i=>v (i.castLE hn)

def ycut (x : V8) (r : Fin 4→ℝ) {n : Nat} (hn : n≤10) := cut (newY x r) hn
def gcut {n : Nat} (hn : n≤10) := cut newG hn
def hcut (x : V8) (r : Fin 4→ℝ) {n : Nat} (hn : n≤10) := cut (newH x r) hn

def tailTheta (x : V8) :=
  (h x-p1At (k x) (fifthSlope x) (w x))/m6At (k x) (v x) (w x)

theorem theta_eq (x : V8) (S : SelectedRoot x) :
    tailTheta x*m6At (k x) (v x) (w x)=h x-p1At (k x) (fifthSlope x) (w x) :=
  div_mul_cancel₀ _ (literal_sixth_hull x S.inBox)

private theorem base_six (x : V8) (r : Fin 4→ℝ) (i : Fin 6) :
    let y := ycut x r (by decide) i
    let g := gcut (by decide) i
    let a := hcut x r (by decide) i
    y*g=g ∧ mAt (k x) y=0 ∧ a+kappa*g=pAt (k x) y := by
  fin_cases i <;> refine ⟨?_,?_,?_⟩ <;>
    norm_num [ycut,gcut,hcut,cut,newY,newG,newH,kappa,pAt,mAt] <;> ring

private theorem base_seven (x : V8) (S : SelectedRoot x) (r : Fin 4→ℝ) (i : Fin 7) :
    let y := ycut x r (by decide) i
    let g := gcut (by decide) i
    let a := hcut x r (by decide) i
    y*g=g ∧ m6At (k x) (v x) y=0 ∧ a+kappa*g=p1At (k x) (fifthSlope x) y := by
  refine Fin.lastCases ?_ (fun j=>?_) i
  · change v x*0=0 ∧ m6At (k x) (v x) (v x)=0 ∧
      fifthAmp x+kappa*0=p1At (k x) (fifthSlope x) (v x)
    have e := (eq_div_iff (literal_fifth_hull x S.inBox)).mp (literal_fifth_slope x)
    refine ⟨by ring,by simp [m6At],?_⟩
    unfold p1At
    linear_combination -e
  · have hb := base_six x r j
    rcases hb with ⟨a,b,c⟩
    change ycut x r (by decide) j*gcut (by decide) j=gcut (by decide) j at a
    change mAt (k x) (ycut x r (by decide) j)=0 at b
    change hcut x r (by decide) j+kappa*gcut (by decide) j=
      pAt (k x) (ycut x r (by decide) j) at c
    refine ⟨a,?_,?_⟩
    · change m6At (k x) (v x) (ycut x r (by decide) j)=0
      simp only [m6At,b,mul_zero]
    · change hcut x r (by decide) j+kappa*gcut (by decide) j=
        p1At (k x) (fifthSlope x) (ycut x r (by decide) j)
      simpa only [p1At,b,mul_zero,add_zero] using c

private theorem profiles7 (x : V8) (S : SelectedRoot x) (r : Fin 4→ℝ) :
    let Y := ycut x r (n:=7) (by decide)
    let G := gcut (n:=7) (by decide)
    let H := hcut x r (n:=7) (by decide)
    H+kappa • G=(fun j=>cfEval (Y j) (p1Coeff (k x) (fifthSlope x))) ∧
    Y*H+kappa • G=(fun j=>cfEval (Y j) (p2Coeff (k x) (fifthSlope x) (v x))) := by
  dsimp only
  constructor
  · funext j
    rw [p1_cf]
    exact (base_seven x S r j).2.2
  · funext j
    rw [p2_cf]
    let Y := ycut x r (by decide) j
    let H := hcut x r (by decide) j
    let G := gcut (by decide) j
    change Y*H+kappa*G=p2At (k x) (fifthSlope x) (v x) Y
    obtain ⟨L,m,P⟩ := base_seven x S r j
    have C := p2_clock (k x) (fifthSlope x) (v x) Y
    change Y*G=G at L
    change m6At (k x) (v x) Y=0 at m
    change H+kappa*G=p1At (k x) (fifthSlope x) Y at P
    rw [m,mul_zero] at C
    linear_combination Y*P-kappa*L+C

private theorem base_eight (x : V8) (S : SelectedRoot x) (r : Fin 4→ℝ) (i : Fin 8) :
    let y := ycut x r (by decide) i
    let g := gcut (by decide) i
    let a := hcut x r (by decide) i
    let M := m6At (k x) (v x) y
    y*g=g ∧ (y-w x)*M=0 ∧
    a+kappa*g=p1At (k x) (fifthSlope x) y+tailTheta x*M := by
  refine Fin.lastCases ?_ (fun j=>?_) i
  · change w x*0=0 ∧ (w x-w x)*m6At (k x) (v x) (w x)=0 ∧
      h x+kappa*0=p1At (k x) (fifthSlope x) (w x)+tailTheta x*m6At (k x) (v x) (w x)
    exact ⟨by ring,by ring,by linear_combination -(theta_eq x S)⟩
  · let Y := ycut x r (by decide) j
    let H := hcut x r (by decide) j
    let G := gcut (by decide) j
    change Y*G=G ∧ (Y-w x)*m6At (k x) (v x) Y=0 ∧
      H+kappa*G=p1At (k x) (fifthSlope x) Y+tailTheta x*m6At (k x) (v x) Y
    obtain ⟨L,M,P⟩ := base_seven x S r j
    change m6At (k x) (v x) Y=0 at M
    rw [M,mul_zero,mul_zero,add_zero]
    exact ⟨L,rfl,P⟩

private theorem profiles8 (x : V8) (S : SelectedRoot x) (r : Fin 4→ℝ) :
    let Y := ycut x r (n:=8) (by decide)
    let G := gcut (n:=8) (by decide)
    let H := hcut x r (n:=8) (by decide)
    let M := fun j=>m6At (k x) (v x) (Y j)
    H+kappa • G=(fun j=>cfEval (Y j) (p1Coeff (k x) (fifthSlope x)))+tailTheta x • M ∧
    Y*H+kappa • G=(fun j=>cfEval (Y j) (p2Coeff (k x) (fifthSlope x) (v x)))+
      (fifthSlope x+w x*tailTheta x) • M := by
  dsimp only
  constructor
  · funext j
    change _=cfEval _ _+_
    rw [p1_cf]
    exact (base_eight x S r j).2.2
  · funext j
    let Y := ycut x r (by decide) j
    let H := hcut x r (by decide) j
    let G := gcut (by decide) j
    let M := m6At (k x) (v x) Y
    change Y*H+kappa*G=cfEval Y (p2Coeff (k x) (fifthSlope x) (v x))+
      (fifthSlope x+w x*tailTheta x)*M
    rw [p2_cf]
    obtain ⟨L,Z,P⟩ := base_eight x S r j
    have C := p2_clock (k x) (fifthSlope x) (v x) Y
    change Y*G=G at L
    change (Y-w x)*M=0 at Z
    change H+kappa*G=p1At (k x) (fifthSlope x) Y+tailTheta x*M at P
    change Y*p1At (k x) (fifthSlope x) Y-p2At (k x) (fifthSlope x) (v x) Y=
      fifthSlope x*M at C
    linear_combination Y*P-kappa*L+C+tailTheta x*Z

/-- The seventh causal row already pays its two exterior reads whenever
it solves its seven literal lower targets. -/
theorem reads_paid7 (x : V8) (S : SelectedRoot x) (r : Fin 4→ℝ) (t : Fin 7→ℝ)
    (p : ∀ j : Fin 6, row t ((ycut x r (by decide))^j.val)=
      (v x)^(j.val+1)/((j.val+1:ℕ):ℝ)+fifthAmp x*hSc (k x) (v x) j)
    (g : row t (gcut (by decide))=fifthAmp x) :
    row t (hcut x r (by decide))=QAt (k x) (v x)*fifthAmp x ∧
    row t (ycut x r (by decide)*hcut x r (by decide))=RAt (k x) (v x)*fifthAmp x := by
  let Y := ycut x r (n:=7) (by decide)
  obtain ⟨E,F⟩ := profiles7 x S r
  have e := polynomial_read t Y (k x) (v x) (fifthAmp x) p (p1Coeff (k x) (fifthSlope x))
  have f := polynomial_read t Y (k x) (v x) (fifthAmp x) p (p2Coeff (k x) (fifthSlope x) (v x))
  dsimp only [Y] at e f
  rw [←E,map_add,map_smul,smul_eq_mul,g,j1_cf,t1_cf] at e
  rw [←F,map_add,map_smul,smul_eq_mul,g,j2_cf,t2_cf] at f
  obtain ⟨first,second⟩ := selected_fifth_paid x S
  have al := action_difference (k x) (v x) (selected_k_zero x S)
  rw [inter_difference,al] at second
  simp only [LAt_eq] at first
  simp only [jp1At,jp2At,tp1At,tp2At] at e f
  have Hpaid : row t (hcut x r (by decide))=QAt (k x) (v x)*fifthAmp x := by
    linear_combination e+first
  exact ⟨Hpaid,by linear_combination f-v x*e+second+v x*Hpaid⟩

/-- The eighth causal row pays its last exterior read, with the actual
quadratic and the proven nonzero shift, not an extra equation premise. -/
theorem reads_paid8 (x : V8) (S : SelectedRoot x) (r : Fin 4→ℝ) (t : Fin 8→ℝ)
    (p : ∀ j : Fin 6, row t ((ycut x r (by decide))^j.val)=
      (w x)^(j.val+1)/((j.val+1:ℕ):ℝ)+h x*hSc (k x) (w x) j)
    (g : row t (gcut (by decide))=h x)
    (ah : row t (hcut x r (by decide))=QAt (k x) (w x)*h x) :
    row t (ycut x r (by decide)*hcut x r (by decide))=RAt (k x) (w x)*h x := by
  let Y := ycut x r (n:=8) (by decide)
  let Z := row t (fun j=>m6At (k x) (v x) (Y j))
  obtain ⟨E,F⟩ := profiles8 x S r
  have pe := polynomial_read t Y (k x) (w x) (h x) p (p1Coeff (k x) (fifthSlope x))
  have pf := polynomial_read t Y (k x) (w x) (h x) p (p2Coeff (k x) (fifthSlope x) (v x))
  dsimp only [Y] at pe pf
  have e := congrArg (fun R : Fin 8→ℝ => row t R) E
  have f := congrArg (fun R : Fin 8→ℝ => row t R) F
  simp only [map_add,map_smul,smul_eq_mul,g,pe,pf,j1_cf,t1_cf,j2_cf,t2_cf] at e f
  change row t (hcut x r (by decide))+kappa*h x=
    (jp1At (k x) (fifthSlope x) (w x)+h x*tp1At (k x) (fifthSlope x) (w x))+
      tailTheta x*Z at e
  change row t (ycut x r (by decide)*hcut x r (by decide))+kappa*h x=
    (jp2At (k x) (fifthSlope x) (v x) (w x)+h x*tp2At (k x) (fifthSlope x) (v x) (w x))+
      (fifthSlope x+w x*tailTheta x)*Z at f
  have a1 : tailTheta x*Z + jp1At (k x) (fifthSlope x) (w x)+
      h x*gapB (k x) (fifthSlope x) (w x)=0 := by
    rw [gapB]
    linear_combination -e+ah
  have a2 := selected_sixth_paid x S
  have a3 := theta_eq x S
  have a4 : (h x-p1At (k x) (fifthSlope x) (w x))*
      (gapD (k x) (fifthSlope x) (v x) (w x)+h x*gapE (k x) (fifthSlope x) (v x) (w x)+
        fifthSlope x*Z)=0 := by
    linear_combination a2+fifthSlope x*m6At (k x) (v x) (w x)*a1-fifthSlope x*Z*a3
  have d := (mul_eq_zero.mp a4).resolve_left (selected_sixth_shift x S).ne'
  simp only [gapD,gapE] at d
  linear_combination f-w x*e+d+w x*ah

#print axioms reads_paid7
#print axioms reads_paid8

end
end RKResearch.Certified.Graded.DIRK13Tail
