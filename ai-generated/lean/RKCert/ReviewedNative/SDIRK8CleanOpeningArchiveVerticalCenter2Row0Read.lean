module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2GateTangent
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2DeckTransport
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The one ordinary word needed for the exact constant zero.
The actual marked pairs are read from the formal cofactor shifts,
and a side-column read can supply both zero identities. No coefficient
table, higher jet, or fifth-row calculation enters. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Row0
open Polynomial SmallProjectiveCubicCut ArchiveQ0 NormalizedTable
open VerticalCenter2Model VerticalCenter2Deck VerticalCenter2Suffix VerticalCenter2Cross
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ReducedDeck
open _root_.RKResearch.Certified.PolynomialFourColumnGuard
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (scale)

variable {R S : Type*} [CommRing R] [CommRing S]

def row0P2 (g u x y : R) : Pair R := ⟨g*rearGuard u*y+cut g u*x,x⟩
def row0P4 (g u v x y : R) : Pair R := reducedMiddle g u v ![x,y,0,0] false
def row0P3 (g u v r : R) : Pair R := reducedMiddle g u v ![0,0,r,0] true

private theorem read_p2 (g u v : R) (r : Fin 4→R) :
    reducedClockDeck g u v r 2=row0P2 g u (r 0) (r 1) := rfl

private theorem read_p4 (g u v : R) (r : Fin 4→R) :
    reducedClockDeck g u v r 4=row0P4 g u v (r 0) (r 1) := by
  change reducedMiddle g u v r false=_
  have h : reducedFrontWedge g u r=
      reducedFrontWedge g u ![r 0,r 1,0,0] := rfl
  simp only [row0P4,reducedMiddle,reducedRightRead,h]

private theorem read_p3 (g u v : R) (r : Fin 4→R) (zero : r 0=0) :
    reducedClockDeck g u v r 3=row0P3 g u v (r 2) := by
  change reducedMiddle g u v r true=_
  have h : reducedRearWedge g v r=reducedRearWedge g v ![0,0,r 2,0] := by
    simp [reducedRearWedge,zero]
  simp only [row0P3,reducedMiddle,reducedLeftRead,h]

private theorem p2_scale (g u s x y : R) :
    row0P2 g u (s*x) (s*y)=archiveScalePair s (row0P2 g u x y) := by
  simp only [row0P2,archiveScalePair]
  congr 1
  ring

omit [CommRing R] in
private theorem row_pair_eq (p q : Pair R) (x : p.x=q.x) (z : p.z=q.z) : p=q := by
  cases p
  cases q
  simp_all

private theorem p4_scale (g u v s x y : R) :
    row0P4 g u v (s*x) (s*y)=archiveScalePair s (row0P4 g u v x y) := by
  apply row_pair_eq <;>
    simp [row0P4,reducedMiddle,reducedRightRead,rightCross,ExteriorPencil.contract,
      reducedFrontWedge,subKernel,scaleKernel,archiveScalePair] <;> ring

private theorem p3_scale (g u v s z : R) :
    row0P3 g u v (s*z)=archiveScalePair s (row0P3 g u v z) := by
  apply row_pair_eq <;>
    simp [row0P3,reducedMiddle,reducedLeftRead,leftCross,ExteriorPencil.contract,
      reducedRearWedge,subKernel,scaleKernel,archiveScalePair] <;> ring

private theorem p2_map (f : R→+*S) (g u x y : R) :
    archiveMapPair f (row0P2 g u x y)=row0P2 (f g) (f u) (f x) (f y) := by
  simp [row0P2,archiveMapPair,cut,rearGuard,map_ofNat]

private theorem p4_map (f : R→+*S) (g u v x y : R) :
    archiveMapPair f (row0P4 g u v x y)=row0P4 (f g) (f u) (f v) (f x) (f y) := by
  have e : (fun j=>f ((![x,y,0,0]:Fin 4→R) j))=(![f x,f y,0,0]:Fin 4→S) := by
    funext j
    fin_cases j <;> simp
  unfold row0P4
  rw [reduced_middle_map,e]

def row0Read (g : R) (p : Fin 6→Pair R) (T : ℕ→R) : R :=
  finishWord p 0 (readSuffix g p T)

private theorem row0_read_congr (g : R) (p q : Fin 6→Pair R) (T : ℕ→R)
    (h1 : p 1=q 1) (h2 : p 2=q 2) (h3 : p 3=q 3) (h4 : p 4=q 4) :
    row0Read g p T=row0Read g q T := by
  change twoMarks (p 1) (p 2) (readTerminal g [some (p 3),some (p 4)] T)=
    twoMarks (q 1) (q 2) (readTerminal g [some (q 3),some (q 4)] T)
  rw [h1,h2,h3,h4]

/-- p₃ uses z only. The actual word excludes p₀, and p₅ is irrelevant
to both reads. This is the literal four-pair scalar evaluator. -/
def row0Probe (g u x y z : R) : Fin 6→Pair R :=
  ![⟨g*(1+u),1⟩,⟨g*(1+2*u),1⟩,row0P2 g u x y,row0P3 g u 2 z,row0P4 g u 2 x y,⟨0,0⟩]

theorem row0_read_scale (g u s t x y z : R) (T : ℕ→R) :
    row0Read g (row0Probe g u (s*x) (s*y) (t*z)) T=
      (s^2*t)*row0Read g (row0Probe g u x y z) T := by
  change twoMarks ⟨g*(1+2*u),1⟩ (row0P2 g u (s*x) (s*y))
    (readTerminal g [some (row0P3 g u 2 (t*z)),some (row0P4 g u 2 (s*x) (s*y))] T)=
      (s^2*t)*twoMarks ⟨g*(1+2*u),1⟩ (row0P2 g u x y)
        (readTerminal g [some (row0P3 g u 2 z),some (row0P4 g u 2 x y)] T)
  rw [p2_scale,p3_scale,p4_scale]
  simp only [twoMarks,readTerminal,archiveScalePair]
  ring

private theorem unmarked_eval (G : R[X]) (u : R) (j : Fin 6) (h : markOrder j=0) :
    evalNormalizedDeckPath G u 0 j=archiveRawReducedDeck (G.eval 0) u (2:R) j := by
  have hm : markOrder j≠1 := by rw [h]; exact Nat.zero_ne_one
  unfold evalNormalizedDeckPath normalizedDeckPath
  rw [ite_eq_right hm,literal_deck_path_eval,zero_add]

private theorem divX_cancel_pair (p q : Pair R[X])
    (eq : archiveScalePair (X:R[X]) p=archiveScalePair X q) : p=q := by
  have hx := congrArg (fun a : Pair R[X]=>a.x.divX) eq
  have hz := congrArg (fun a : Pair R[X]=>a.z.divX) eq
  have dd (f : R[X]) : (X*f).divX=f := by
    ext i
    rw [coeff_divX,coeff_X_mul]
  have ex : p.x=q.x := by simpa only [archiveScalePair,dd] using hx
  have ez : p.z=q.z := by simpa only [archiveScalePair,dd] using hz
  cases p
  cases q
  simp_all

/-- Read the four actual normalized word pairs from only R₀,R₁'s
formal first coefficients and the literal R₂. -/
theorem row0_actual_word_read (G : R[X]) (g u : R)
    (origin : G.eval 0=g)
    (zero0 : archiveRawNormalizedR g u (2:R) 0=0)
    (zero1 : archiveRawNormalizedR g u (2:R) 1=0) (T : ℕ→R) :
    let r:=rawCofactorPath G u
    row0Read g (evalNormalizedDeckPath G u 0) T=
      row0Read g (row0Probe g u ((r 0).coeff 1) ((r 1).coeff 1)
        (archiveRawNormalizedR g u (2:R) 2)) T := by
  let r:=rawCofactorPath G u
  let v : R[X]:=X+C (2:R)
  have h0 : (r 0).coeff 0=0 := by
    change (rawCofactorPath G u 0).coeff 0=0
    rwa [raw_cofactor_path_constant,origin]
  have h1 : (r 1).coeff 0=0 := by
    change (rawCofactorPath G u 1).coeff 0=0
    rwa [raw_cofactor_path_constant,origin]
  have x0 : X*(r 0).divX=r 0 := by
    simpa only [h0,C_0,add_zero] using X_mul_divX_add (r 0)
  have x1 : X*(r 1).divX=r 1 := by
    simpa only [h1,C_0,add_zero] using X_mul_divX_add (r 1)
  have ev (i : Fin 4) : (r i).divX.eval 0=(r i).coeff 1 := by
    rw [←coeff_zero_eq_eval_zero,coeff_divX]
  have split := literal_deck_path_split G u (by rwa [origin]) (by rwa [origin])
  have norm2 : normalizedDeckPath G u 2=row0P2 G (C u) (r 0).divX (r 1).divX := by
    have h := congrFun split (2:Fin 6)
    change reducedClockDeck G (C u) v r 2=
      archiveScalePair ((X:R[X])^markOrder (2:Fin 6)) (normalizedDeckPath G u 2) at h
    rw [show markOrder (2:Fin 6)=1 by decide,pow_one] at h
    rw [read_p2,←x0,←x1,p2_scale] at h
    exact (divX_cancel_pair _ _ h).symm
  have norm4 : normalizedDeckPath G u 4=row0P4 G (C u) v (r 0).divX (r 1).divX := by
    have h := congrFun split (4:Fin 6)
    change reducedClockDeck G (C u) v r 4=
      archiveScalePair ((X:R[X])^markOrder (4:Fin 6)) (normalizedDeckPath G u 4) at h
    rw [show markOrder (4:Fin 6)=1 by decide,pow_one] at h
    rw [read_p4,←x0,←x1,p4_scale] at h
    exact (divX_cancel_pair _ _ h).symm
  have evV : v.eval 0=(2:R) := by simp [v]
  apply row0_read_congr
  · have e := unmarked_eval G u 1 (by decide)
    rw [origin] at e
    exact e
  · change archiveMapPair (evalRingHom (0:R)) (normalizedDeckPath G u 2)=
      row0P2 g u ((r 0).coeff 1) ((r 1).coeff 1)
    rw [norm2,p2_map]
    simp only [coe_evalRingHom,eval_C,origin,ev]
  · rw [unmarked_eval G u 3 (by decide),origin]
    change reducedClockDeck g u 2 (archiveRawNormalizedR g u 2) 3=
      row0P3 g u 2 (archiveRawNormalizedR g u 2 2)
    exact read_p3 _ _ _ _ zero0
  · change archiveMapPair (evalRingHom (0:R)) (normalizedDeckPath G u 4)=
      row0P4 g u 2 ((r 0).coeff 1) ((r 1).coeff 1)
    rw [norm4,p4_map]
    simp only [coe_evalRingHom,eval_C,origin,evV,ev]

/-- No nonvanishing of R₂ is assumed. The supplied side relation is
the ordinary Laplace consequence of the three paid two-column wedges.
The zeroRead premise is one row-0-only characteristic-zero certificate. -/
theorem row0_probe_zero_of_side [IsDomain R] (g u x y r2 r3 : R)
    (D Cside : Fin 3→R) (T : ℕ→R) (tangent : y*r2=x*r3)
    (side : ∀l,D l*r3=Cside l*r2)
    (allZero : (∀ l,D l=0) → r2=0)
    (zeroRead : ∀l,row0Read g (row0Probe g u (D l) (Cside l) 1) T=0) :
    row0Read g (row0Probe g u x y r2) T=0 := by
  classical
  have scale : row0Read g (row0Probe g u x y r2) T=
      r2*row0Read g (row0Probe g u x y 1) T := by
    simpa only [one_mul,one_pow,mul_one] using row0_read_scale g u 1 r2 x y 1 T
  rw [scale]
  by_cases hr : r2=0
  · rw [hr,zero_mul]
  · by_cases hd : ∃l,D l≠0
    · obtain ⟨l,nl⟩:=hd
      have r : D l*y=Cside l*x := by
        apply mul_left_cancel₀ hr
        have e:=side l
        linear_combination D l*tangent+x*e
      have s := row0_read_scale g u (D l) 1 x y 1 T
      have s' := row0_read_scale g u x 1 (D l) (Cside l) 1 T
      rw [r,mul_comm (D l) x,mul_comm (Cside l) x,s',zeroRead l] at s
      have z : D l^2*row0Read g (row0Probe g u x y 1) T=0 := by
        simpa only [mul_one,mul_zero] using s.symm
      have h:=(mul_eq_zero.mp z).resolve_left (pow_ne_zero 2 nl)
      rw [h,mul_zero]
    · have e (l : Fin 3) : D l=0 := by
        by_contra n
        exact hd ⟨l,n⟩
      exact (hr (allZero e)).elim

omit [CommRing R] in
private theorem col_eq (c d : Segre.Col R) (a : c.a=d.a) (b : c.b=d.b) (z : c.c=d.c) :
    c=d := by
  cases c
  cases d
  simp_all

private theorem side_scale_swap (c d : Segre.Col R) (h : ∀ k,cross c d k=0) (l : Fin 3) :
    scale (columnEntry d l) c=scale (columnEntry c l) d := by
  have ab : c.a*d.b-c.b*d.a=0:=h 0
  have ac : c.a*d.c-c.c*d.a=0:=h 1
  have bc : c.b*d.c-c.c*d.b=0:=h 2
  fin_cases l
  · apply col_eq
    · change d.a*c.a=c.a*d.a
      ring
    · change d.a*c.b=c.a*d.b
      linear_combination -ab
    · change d.a*c.c=c.a*d.c
      linear_combination -ac
  · apply col_eq
    · change d.b*c.a=c.b*d.a
      linear_combination ab
    · change d.b*c.b=c.b*d.b
      ring
    · change d.b*c.c=c.b*d.c
      linear_combination -bc
  · apply col_eq
    · change d.c*c.a=c.c*d.a
      linear_combination ac
    · change d.c*c.b=c.c*d.b
      linear_combination bc
    · change d.c*c.c=c.c*d.c
      ring

private theorem det_scale_last (x : R) (a b c : Segre.Col R) :
    Segre.det a b (scale x c)=x*Segre.det a b c := by
  simp only [Segre.det,scale]
  ring

/-- The signed R₂/R₃ both have the same `-64*g^4` factor in this
order. This proves the side relation over a ring, including where
that factor or every chosen coordinate is zero. -/
theorem side_cofactors_on_cubic (g u : R) (clean : u^2=1+2*u)
    (root : centerTwoCubic u g=0) :
    let Cside:=sideColumn false g u
    let D:=sideColumn true g u
    let r:=archiveRawNormalizedR g u (2:R)
    (∀ l,columnEntry D l*r 3=columnEntry Cside l*r 2) ∧
      ((∀ l,columnEntry D l=0) → r 2=0) := by
  let Cside:=sideColumn false g u
  let D:=sideColumn true g u
  let r:=archiveRawNormalizedR g u (2:R)
  let z:=normalized g u (2:R)
  let k:=-(64:R)*g^4
  have wedge (j : Fin 3) : cross Cside D j=0 := by
    have e:=actual_cross_factor (cleanBase u clean) g j
    rw [clean_base_opening,root,zero_mul] at e
    exact e
  have h2 : r 2=k*Segre.det (z 0) (z 1) D := by
    change Segre.det (z 0) (z 1) (normalized g u (2:R) 3)=_
    rw [normalized_three_scale,det_scale_last]
  have h3 : r 3=k*Segre.det (z 0) (z 1) Cside := by
    change -Segre.det (z 0) (z 1) (normalized g u (2:R) 2)=_
    rw [normalized_two_scale,det_scale_last]
    change -((64:R)*g^4*Segre.det (z 0) (z 1) Cside)=
      (-(64:R)*g^4)*Segre.det (z 0) (z 1) Cside
    ring
  constructor
  · intro l
    have h:=congrArg (Segre.det (z 0) (z 1)) (side_scale_swap Cside D wedge l)
    simp only [det_scale_last] at h
    change columnEntry D l*r 3=columnEntry Cside l*r 2
    rw [h2,h3]
    linear_combination k*h
  · intro allZero
    have e : D=⟨0,0,0⟩:=col_eq _ _ (allZero 0) (allZero 1) (allZero 2)
    change r 2=0
    rw [h2,e]
    simp [Segre.det]

/-- Turn a three-coordinate characteristic-zero certificate for
a single word into the actual normalized read on the formal path.
No raw cofactor derivative is evaluated by this theorem. -/
theorem row0_zero_on_second_path [IsDomain R] (a u w : R)
    (clean : u^2=1+2*u) (root : centerTwoCubic u a=0)
    (inverse : w*(rawGatePoly u (2:R)).derivative.eval a=1) (T : ℕ→R)
    (zeroRead : ∀ l,row0Read a (row0Probe a u
        (columnEntry (sideColumn true a u) l) (columnEntry (sideColumn false a u) l) 1) T=0) :
    row0Read a (evalNormalizedDeckPath (rawGateSecondPath u a w) u 0) T=0 := by
  obtain ⟨h0,h1⟩:=exact_clean_raw_R01_zero_on_cubic u a clean root
  obtain ⟨side,allZero⟩:=side_cofactors_on_cubic a u clean root
  rw [row0_actual_word_read _ a u (raw_gate_second_path_constant u a w) h0 h1 T]
  exact row0_probe_zero_of_side _ _ _ _ _ _ _ _ T (center_two_gate_tangent u a w inverse h0 h1)
    side allZero zeroRead

/-- Only the constant of the normalized ordinary row with index 0.
The explicit two-word premise is still the arithmetic obligation. -/
theorem factored_row0_zero_on_second_path [IsDomain R] (a u w d ε : R) (front : Fin 3→R)
    (clean : u^2=1+2*u) (root : centerTwoCubic u a=0)
    (inverse : w*(rawGatePoly u (2:R)).derivative.eval a=1)
    (zeroRead : ∀ (l : Fin 3) (b : Bool),row0Read a (row0Probe a u
        (columnEntry (sideColumn true a u) l) (columnEntry (sideColumn false a u) l) 1)
          (signedArchiveFlow a 2 (if b then [none] else []))=0) :
    factoredOrdinaryRow 2 0 a 2 front ε
        (evalNormalizedDeckPath (rawGateSecondPath u a w) u 0) d 0=(fun _=>0) := by
  let p:=evalNormalizedDeckPath (rawGateSecondPath u a w) u 0
  have h : row0Read a p (signedArchiveFlow a 2 [none])=0 :=
    row0_zero_on_second_path a u w clean root inverse _ (fun l=>zeroRead l true)
  have f : row0Read a p (signedArchiveFlow a 2 [])=0 :=
    row0_zero_on_second_path a u w clean root inverse _ (fun l=>zeroRead l false)
  have h0 : factoredNodal 2 0 a 2 p d 0=⟨0,0,0⟩ := by
    unfold factoredNodal
    change (⟨0*(p 5).z*row0Read a p (signedArchiveFlow a 2 [none]),
      -(0*(p 5).z)*finishWord p 0 (readSuffix a p (moment (verticalShiftQuot a 2 2)))-
        d*row0Read a p (signedArchiveFlow a 2 []),
      -(ordinaryPair p 0).z*d*row0Read a p (signedArchiveFlow a 2 [none])⟩:CenterNodal R)=⟨0,0,0⟩
    simp only [h,f,zero_mul,mul_zero,neg_zero,sub_zero]
  funext j
  change factoredOrdinaryRow 2 0 a 2 front ε p d 0 j=0
  have be (q y : R) : archiveCenterBE 2 2 q y ⟨0,0,0⟩=0 := by
    simp [archiveCenterBE,archiveDividedBE]
  have ze (q y : R) : archiveCenterZE 2 2 q y ⟨0,0,0⟩=0 := by
    simp [archiveCenterZE,archiveDividedZE]
  fin_cases j <;> simp [factoredOrdinaryRow,h0,be,ze]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Row0
