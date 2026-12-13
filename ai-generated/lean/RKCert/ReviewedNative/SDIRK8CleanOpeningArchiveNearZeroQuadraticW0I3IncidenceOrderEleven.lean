module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ExplicitTimeKernel
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceSignedQuotient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! The actual short tape comparison has one factor t^11:
A contributes t^3 and each Z contributes t^4. This is an
identity in the forward direction, with no cancellation. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open SmallProjectiveCubicCut
open VerticalCenter2Suffix (ordinaryPair firstMark secondMark)
open IntegerPolyRootReplay (eval shift eval_shift)

variable {R : Type*} [CommRing R]

def quadraticI3TapeDrop (width : ℕ) (P : QuadraticTimeTapes) : QuadraticTimeTapes :=
  fun j=>(P j).drop width

theorem quadratic_I3_tape_drop_read (t z : R) (k : ℕ) (P : QuadraticTimeTapes)
    (fit : ∀ j,(P j).take k=List.replicate k 0) :
    quadraticTapeRead t z P=t^k*quadraticTapeRead t z (quadraticI3TapeDrop k P) := by
  have sh (j : Fin 4) (n : ℕ) : shift ((P j).drop k) n=List.replicate n 0++(P j).drop k := by
    induction n with
    | zero=>rfl
    | succ n ih=>simp only [shift,ih,List.replicate_succ,List.cons_append]
  have h (j : Fin 4) : eval (P j) t=t^k*eval ((P j).drop k) t := by
    rw [←eval_shift,sh,←fit j,List.take_append_drop]
  simp only [quadraticTapeRead,quadraticI3TapeDrop,h]
  ring

theorem quadratic_W0_I3_middle_prefix_zeros :
    (∀ j,(quadraticW0I3MiddleLeftCheckedTape j).take 2=List.replicate 2 0) ∧
    (∀ j,(quadraticW0I3MiddleLeftMassCheckedTape j).take 2=List.replicate 2 0) ∧
    (∀ j,(quadraticW0I3RightMassCheckedTape j).take 1=List.replicate 1 0) ∧
    (∀ j,(quadraticW0I3RightDefectPremixFinalTape j).take 1=List.replicate 1 0) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro j <;> fin_cases j <;> rfl

theorem quadratic_I3_suffix_remove_three (t Lx Lz P F : R) (i : Fin 3) :
    quadraticI3SuffixFromBands t (quadraticI3SuffixBands (t^2*Lx) (t^2*Lz) (t*P) (t*F)) i=
      t^3*quadraticI3SuffixFromBands t (quadraticI3SuffixBands Lx Lz P F) i := by
  fin_cases i <;> simp [quadraticI3SuffixFromBands,quadraticI3SuffixBands] <;> ring

theorem quadratic_I3_ordinary_suffix_scale (t d c : R) (a n S : Fin 3→R)
    (p : Fin 6→Pair R) (V : Fin 6→R) (i : Fin 3) :
    quadraticI3GradedShortA t d a p n (fun k=>c*S k) V i=c*quadraticI3GradedShortA t d a p n S V i ∧
    quadraticI3GradedShortZ t d p (fun k=>c*S k) V i=c*quadraticI3GradedShortZ t d p S V i := by
  let T:=quadraticI3GradedTerminalHead t d V
  have he : quadraticI3SharedE p (fun k=>c*S k) T i=c*quadraticI3SharedE p S T i := by
    simp only [quadraticI3SharedE,quadraticI3FinishOpeningsAt,quadraticI3SuffixHead]
    ring
  have ho : quadraticI3SharedO t p (fun k=>c*S k) T i=c*quadraticI3SharedO t p S T i := by
    simp only [quadraticI3SharedO,quadraticI3FinishOpeningsAt,quadraticI3SuffixHead]
    ring
  constructor
  · simp only [quadraticI3GradedShortA,he,ho,quadraticI3GradedBE,T]
    ring
  · simp only [quadraticI3GradedShortZ,he,ho,quadraticI3GradedZE,T]
    ring

def quadraticI3ExplicitCoreRow (t d m n l Q2 Lx Lz P F : R) (a b : Pair R)
    (forward : Fin 3→R) (V : Fin 6→R) : Pair R :=
  let h:=quadraticI3GradedRearCubic d V
  let e:=quadraticI3ExplicitEO t m n l Q2 Lx Lz P F a b h
  let E:=e.1.1+t*e.1.2
  let O:=e.2.1+t*e.2.2
  let q:=t*m
  let y:=m-t*n
  ⟨archiveForwardP forward n m*quadraticI3GradedBE d V q y E O,
    quadraticI3ExplicitZTail h q y m E (3*e.2.2-m*e.1.2+n*E)⟩

theorem quadratic_I3_explicit_core_row (t d m n l Q2 Lx Lz P F : R) (a b : Pair R)
    (forward N : Fin 3→R) (p : Fin 6→Pair R) (V : Fin 6→R) (i : Fin 3)
    (hr : ordinaryPair p i=⟨t*n,m⟩) (hn : N i=n)
    (ha : p (firstMark i)=⟨t*a.x,a.z⟩) (hb : p (secondMark i)=⟨t*b.x,b.z⟩)
    (h5 : p 5=⟨l-t*Q2,l⟩) :
    let S:=quadraticI3SuffixFromBands t (quadraticI3SuffixBands Lx Lz P F)
    let row:=quadraticI3ExplicitCoreRow t d m n l Q2 Lx Lz P F a b forward V
    quadraticI3GradedShortA t d forward p N S V i=row.x ∧
      quadraticI3GradedShortZ t d p S V i=t*row.z := by
  let h:=quadraticI3GradedRearCubic d V
  let S:=quadraticI3SuffixFromBands t (quadraticI3SuffixBands Lx Lz P F)
  let T:=quadraticI3GradedTerminalHead t d V
  let e:=quadraticI3ExplicitEO t m n l Q2 Lx Lz P F a b h
  let E:=e.1.1+t*e.1.2
  let O:=e.2.1+t*e.2.2
  let q:=t*m
  let y:=m-t*n
  have ee := quadratic_I3_explicit_eo_read t d m n l Q2 Lx Lz P F a b V
  have he : quadraticI3SharedE p S T i=E := by
    simpa only [quadraticI3SharedE,ha,hb,h5] using ee.1
  have ho : quadraticI3SharedO t p S T i=O := by
    simpa only [quadraticI3SharedO,ha,hb,h5,hr] using ee.2
  have head0 := quadratic_I3_explicit_eo_zero_face t m n l Q2 Lx Lz P F a b h
  have head : 3*e.2.1=m*e.1.1 := by
    rw [head0.1,head0.2]
    ring
  constructor
  · change archiveForwardP forward (N i) (ordinaryPair p i).z*
      quadraticI3GradedBE d V (t*(ordinaryPair p i).z) ((ordinaryPair p i).z-(ordinaryPair p i).x)
        (quadraticI3SharedE p S T i) (quadraticI3SharedO t p S T i)=
      archiveForwardP forward n m*quadraticI3GradedBE d V q y E O
    rw [he,ho,hr,hn]
  · change quadraticI3GradedZE d V (t*(ordinaryPair p i).z)
      ((ordinaryPair p i).z-(ordinaryPair p i).x)
      (quadraticI3SharedE p S T i) (quadraticI3SharedO t p S T i)=
        t*quadraticI3ExplicitZTail h q y m E (3*e.2.2-m*e.1.2+n*E)
    rw [he,ho,hr]
    exact quadratic_I3_explicit_Z_factor t d m n e.1.1 e.1.2 e.2.1 e.2.2 V head

def quadraticI3ExplicitCoreDeck (o : R) (Q : Fin 3→R) : Fin 6→Pair R :=
  ![⟨4+o,2⟩,⟨3+o,1⟩,⟨Q 1,Q 0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,Q 0⟩]

def quadraticI3ExplicitCore (t d o : R) (Q : Fin 3→R) (V : Fin 6→R) (Lx Lz P F : R) : R :=
  let n:=quadraticI3IncidenceOpeningNumerators o Q
  let a:=quadraticI3IncidenceForward o
  let p:=quadraticI3IncidenceOpeningDeck t o Q
  let U:=quadraticI3ExplicitCoreDeck o Q
  let row:=fun i=>quadraticI3ExplicitCoreRow t d (ordinaryPair U i).z (n i) (Q 0) (Q 2) Lx Lz P F
    (U (firstMark i)) (U (secondMark i)) a V
  quadraticI3SignedShort (fun i=>(row i).x) (fun i=>(row i).z) (quadraticI3ShortWedge p n)

def quadraticW0I3IncidenceShortCore (k : ℕ) (t z d : R) : R :=
  let r:=fun n p=>quadraticTapeRead t z (quadraticTapePrefix k (quadraticI3TapeDrop n p))
  quadraticI3ExplicitCore t d (z^3-9*z) (quadraticW0I3IncidenceOpeningQ k t z)
    (quadraticW0I3IncidencePowerRead k t z)
    (r 2 quadraticW0I3MiddleLeftCheckedTape) (r 2 quadraticW0I3MiddleLeftMassCheckedTape)
    (r 1 quadraticW0I3RightMassCheckedTape) (r 1 quadraticW0I3RightDefectPremixFinalTape)

private theorem i3_signed_scale_3_4 (t : R) (A Z : Fin 3→R) (W : Fin 3→Fin 3→R) :
    quadraticI3SignedShort (fun i=>t^3*A i) (fun i=>t^4*Z i) W=t^11*quadraticI3SignedShort A Z W := by
  simp only [quadraticI3SignedShort]
  ring

theorem quadratic_W0_I3_tape_signed_factor (t z d : R) (nil : t^16=0) :
    quadraticW0I3IncidenceTapeSigned t z d=t^11*quadraticW0I3IncidenceShortCore 16 t z d := by
  let o:=z^3-9*z
  let Q:=quadraticW0I3IncidenceOpeningQ 16 t z
  let V:=quadraticW0I3IncidencePowerRead 16 t z
  let a:=quadraticI3IncidenceForward o
  let p:=quadraticI3IncidenceOpeningDeck t o Q
  let U:=quadraticI3ExplicitCoreDeck o Q
  let n:=quadraticI3IncidenceOpeningNumerators o Q
  let r:=fun j b=>quadraticTapeRead t z (quadraticTapePrefix 16 (quadraticI3TapeDrop j b))
  let Lx:=r 2 quadraticW0I3MiddleLeftCheckedTape
  let Lz:=r 2 quadraticW0I3MiddleLeftMassCheckedTape
  let P:=r 1 quadraticW0I3RightMassCheckedTape
  let F:=r 1 quadraticW0I3RightDefectPremixFinalTape
  let S:=quadraticI3SuffixFromBands t (quadraticI3SuffixBands Lx Lz P F)
  let Sfull:=quadraticI3SuffixFromBands t (quadraticW0I3SuffixTapeBands t z)
  let row:=fun i=>quadraticI3ExplicitCoreRow t d (ordinaryPair U i).z (n i) (Q 0) (Q 2) Lx Lz P F
    (U (firstMark i)) (U (secondMark i)) a V
  have read (k : ℕ) (b : QuadraticTimeTapes) (fit : ∀ j,(b j).take k=List.replicate k 0) :
      quadraticTapeRead t z b=t^k*r k b :=
    (quadratic_I3_tape_drop_read t z k b fit).trans (congrArg (fun v=>t^k*v)
      (quadratic_tape_prefix_read_of_nil t z 16 (quadraticI3TapeDrop k b) nil).symm)
  obtain ⟨f0,f1,f2,f3⟩:=quadratic_W0_I3_middle_prefix_zeros
  have hs : Sfull=(fun j=>t^3*S j) := by
    funext j
    change quadraticI3SuffixFromBands t (quadraticI3SuffixBands
      (quadraticTapeRead t z quadraticW0I3MiddleLeftCheckedTape)
      (quadraticTapeRead t z quadraticW0I3MiddleLeftMassCheckedTape)
      (quadraticTapeRead t z quadraticW0I3RightMassCheckedTape)
      (quadraticTapeRead t z quadraticW0I3RightDefectPremixFinalTape)) j=t^3*S j
    rw [read 2 _ f0, read 2 _ f1, read 1 _ f2, read 1 _ f3,pow_one]
    exact quadratic_I3_suffix_remove_three t Lx Lz P F j
  have hOrd (i : Fin 3) : ordinaryPair p i=⟨t*n i,(ordinaryPair U i).z⟩ := by fin_cases i <;> rfl
  have hFirst (i : Fin 3) : p (firstMark i)=⟨t*(U (firstMark i)).x,(U (firstMark i)).z⟩ := by
    fin_cases i <;> rfl
  have hSecond (i : Fin 3) : p (secondMark i)=⟨t*(U (secondMark i)).x,(U (secondMark i)).z⟩ := by
    fin_cases i <;> rfl
  have hFive : p 5=⟨Q 0-t*Q 2,Q 0⟩ := rfl
  have fit (i : Fin 3) : quadraticI3GradedShortA t d a p n S V i=(row i).x ∧
      quadraticI3GradedShortZ t d p S V i=t*(row i).z :=
    quadratic_I3_explicit_core_row t d (ordinaryPair U i).z (n i) (Q 0) (Q 2) Lx Lz P F
      (U (firstMark i)) (U (secondMark i)) a n p V i (hOrd i) rfl (hFirst i) (hSecond i) hFive
  have fa (i : Fin 3) : (quadraticW0I3IncidenceTapeRow t z d i).x=t^3*(row i).x := by
    change quadraticI3GradedShortA t d a p n Sfull V i=_
    rw [hs,(quadratic_I3_ordinary_suffix_scale t d (t^3) a n S p V i).1,(fit i).1]
  have fz (i : Fin 3) : (quadraticW0I3IncidenceTapeRow t z d i).z=t^4*(row i).z := by
    change quadraticI3GradedShortZ t d p Sfull V i=_
    rw [hs,(quadratic_I3_ordinary_suffix_scale t d (t^3) a n S p V i).2,(fit i).2,←mul_assoc,←pow_succ]
  let W:=quadraticI3ShortWedge p n
  change quadraticI3SignedShort (fun i=>(quadraticW0I3IncidenceTapeRow t z d i).x)
    (fun i=>(quadraticW0I3IncidenceTapeRow t z d i).z) W=
      t^11*quadraticI3SignedShort (fun i=>(row i).x) (fun i=>(row i).z) W
  rw [funext fa,funext fz,i3_signed_scale_3_4]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
