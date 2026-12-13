module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceOrderEleven
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Ring maps on the exact divided ordinary circuit.
No t is cancelled to prove the Z-tail map. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open SmallProjectiveCubicCut
open IntegralWord (mass)

variable {R U : Type*} [CommRing R] [CommRing U]

theorem quadratic_I3_explicit_eo_map (f : R→+*U) (t m n l Q2 Lx Lz P F : R) (a b : Pair R) (h : Fin 3→R) :
    let e:=quadraticI3ExplicitEO t m n l Q2 Lx Lz P F a b h
    ((f e.1.1,f e.1.2),(f e.2.1,f e.2.2))=
      quadraticI3ExplicitEO (f t) (f m) (f n) (f l) (f Q2) (f Lx) (f Lz) (f P) (f F)
        (archiveMapPair f a) (archiveMapPair f b) (fun i=>f (h i)) := by
  let w:=quadraticI3ExplicitWord4 a b Lx Lz P F
  let w':=quadraticI3ExplicitWord4 (archiveMapPair f a) (archiveMapPair f b) (f Lx) (f Lz) (f P) (f F)
  let B:=quadraticI3ExplicitHead0 h
  let C:=quadraticI3ExplicitHead1 t h
  let B':=quadraticI3ExplicitHead0 (fun i=>f (h i))
  let C':=quadraticI3ExplicitHead1 (f t) (fun i=>f (h i))
  let X:=fun j=>B (j+1)
  let Y:=fun j=>C (j+1)-(B j+t*C j)
  let X':=fun j=>B' (j+1)
  let Y':=fun j=>C' (j+1)-(B' j+(f t)*C' j)
  let e (j : ℕ):=quadraticI3ExplicitRead t B C w j
  let e' (j : ℕ):=quadraticI3ExplicitRead (f t) B' C' w' j
  let o:=quadraticI3ExplicitRead t X Y w 0
  let o':=quadraticI3ExplicitRead (f t) X' Y' w' 0
  have hw : w.map (Option.map (quadraticI3ExplicitMarkMap f))=w' := by
    simp only [w,w',quadraticI3ExplicitWord4,List.map_cons,List.map_nil,Option.map_some,
      quadraticI3ExplicitMarkMap,archiveMapPair,map_zero,map_sub,map_mul,map_ofNat]
  have hB (j : ℕ) : f (B j)=B' j := by
    simp only [B,B',quadraticI3ExplicitHead0,map_mul,map_ofNat,map_natCast]
  have hC (j : ℕ) : f (C j)=C' j := by
    simp only [C,C',quadraticI3ExplicitHead1,map_add,map_mul,map_natCast]
  have hX : (fun j=>f (X j))=X' := by
    funext j
    exact hB (j+1)
  have hY : (fun j=>f (Y j))=Y' := by
    funext j
    simp only [Y,Y',map_sub,map_add,map_mul,hB,hC]
  have ee (j : ℕ) : (f (e j).1,f (e j).2)=e' j := by
    change _=quadraticI3ExplicitRead (f t) B' C' w' j
    rw [←funext hB,←funext hC,←hw]
    exact quadratic_I3_explicit_read_map f t B C w j
  have oo : (f o.1,f o.2)=o' := by
    change _=quadraticI3ExplicitRead (f t) X' Y' w' 0
    rw [←hX,←hY,←hw]
    exact quadratic_I3_explicit_read_map f t X Y w 0
  have e0 (j : ℕ) : f (e j).1=(e' j).1 := congrArg Prod.fst (ee j)
  have e1 (j : ℕ) : f (e j).2=(e' j).2 := congrArg Prod.snd (ee j)
  have o0 : f o.1=o'.1 := congrArg Prod.fst oo
  have o1 : f o.2=o'.2 := congrArg Prod.snd oo
  change ((f (l*((e 1).1-(e 0).1)), f (l*((e 1).2-(e 0).2)+Q2*((e 0).1+t*(e 0).2))),
      (f ((-(m*l))*o.1), f ((-(m*l))*o.2+(n*l+m*Q2)*(o.1+t*o.2))))=
    (((f l)*((e' 1).1-(e' 0).1), (f l)*((e' 1).2-(e' 0).2)+(f Q2)*((e' 0).1+(f t)*(e' 0).2)),
      ((-((f m)*(f l)))*o'.1,
        (-((f m)*(f l)))*o'.2+((f n)*(f l)+(f m)*(f Q2))*(o'.1+(f t)*o'.2)))
  simp only [map_sub,map_mul,map_add,map_neg,e0,e1,o0,o1]

private theorem i3_explicit_cubic_map (f : R→+*U) (d : R) (V : Fin 6→R) :
    (fun i=>f (quadraticI3GradedRearCubic d V i))=
      quadraticI3GradedRearCubic (f d) (fun j=>f (V j)) := by
  funext i
  fin_cases i <;> simp [quadraticI3GradedRearCubic,quadraticScaledHeadA,quadraticScaledHeadB,
    quadraticScaledHeadHalfC,map_ofNat]

private theorem i3_explicit_be_map (f : R→+*U) (d : R) (V : Fin 6→R) (q y E O : R) :
    f (quadraticI3GradedBE d V q y E O)=
      quadraticI3GradedBE (f d) (fun j=>f (V j)) (f q) (f y) (f E) (f O) := by
  simp [quadraticI3GradedBE,quadraticI3GradedRearQuintic,quadraticI3RearQuinticTerms,map_ofNat]

theorem quadratic_I3_explicit_core_row_map (f : R→+*U) (t d m n l Q2 Lx Lz P F : R)
    (a b : Pair R) (forward : Fin 3→R) (V : Fin 6→R) :
    archiveMapPair f (quadraticI3ExplicitCoreRow t d m n l Q2 Lx Lz P F a b forward V)=
      quadraticI3ExplicitCoreRow (f t) (f d) (f m) (f n) (f l) (f Q2) (f Lx) (f Lz) (f P) (f F)
        (archiveMapPair f a) (archiveMapPair f b) (fun i=>f (forward i)) (fun j=>f (V j)) := by
  let h:=quadraticI3GradedRearCubic d V
  let h':=quadraticI3GradedRearCubic (f d) (fun j=>f (V j))
  let e:=quadraticI3ExplicitEO t m n l Q2 Lx Lz P F a b h
  let e':=quadraticI3ExplicitEO (f t) (f m) (f n) (f l) (f Q2) (f Lx) (f Lz) (f P) (f F)
    (archiveMapPair f a) (archiveMapPair f b) h'
  have hC : (fun i=>f (h i))=h' := i3_explicit_cubic_map f d V
  have hC' (i : Fin 3) : f (h i)=h' i := congrFun hC i
  have he : ((f e.1.1,f e.1.2),(f e.2.1,f e.2.2))=e' := by
    dsimp only [e']
    rw [←hC]
    exact quadratic_I3_explicit_eo_map f t m n l Q2 Lx Lz P F a b h
  have E0 : f e.1.1=e'.1.1 := congrArg (fun a : (U×U)×(U×U)=>a.1.1) he
  have E1 : f e.1.2=e'.1.2 := congrArg (fun a : (U×U)×(U×U)=>a.1.2) he
  have O0 : f e.2.1=e'.2.1 := congrArg (fun a : (U×U)×(U×U)=>a.2.1) he
  have O1 : f e.2.2=e'.2.2 := congrArg (fun a : (U×U)×(U×U)=>a.2.2) he
  let E:=e.1.1+t*e.1.2
  let O:=e.2.1+t*e.2.2
  let E':=e'.1.1+(f t)*e'.1.2
  let O':=e'.2.1+(f t)*e'.2.2
  let q:=t*m
  let y:=m-t*n
  let q':=f t*f m
  let y':=f m-f t*f n
  have hE : f E=E' := by simp only [E,E',map_add,map_mul,E0,E1]
  have hO : f O=O' := by simp only [O,O',map_add,map_mul,O0,O1]
  have hq : f q=q' := map_mul f _ _
  have hy : f y=y' := by simp only [y,y',map_sub,map_mul]
  change (⟨f (archiveForwardP forward n m*quadraticI3GradedBE d V q y E O),
    f (quadraticI3ExplicitZTail h q y m E (3*e.2.2-m*e.1.2+n*E))⟩ : Pair U)=
    ⟨archiveForwardP (fun i=>f (forward i)) (f n) (f m)*
        quadraticI3GradedBE (f d) (fun j=>f (V j)) q' y' E' O',
      quadraticI3ExplicitZTail h' q' y' (f m) E' (3*e'.2.2-(f m)*e'.1.2+(f n)*E')⟩
  simp only [i3_explicit_be_map,archiveForwardP,quadraticI3ExplicitZTail,map_add,map_sub,
    map_mul,map_neg,map_pow,map_ofNat,hq,hy,hE,hO,hC',O1,E1]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
