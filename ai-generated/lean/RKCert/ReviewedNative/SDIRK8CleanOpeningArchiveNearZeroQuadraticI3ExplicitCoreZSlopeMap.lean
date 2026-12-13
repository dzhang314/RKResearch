module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ExplicitCoreZSlope

@[expose] public section

/-! The explicit-t slope is a polynomial expression in the tape
parameters, so its constant read only observes their constants. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open SmallProjectiveCubicCut
open IntegralWord (mass)
variable {R U : Type*} [CommRing R] [CommRing U]

private def i3_three_map (f : R→+*U) (p : QuadraticI3ThreeTime R) : QuadraticI3ThreeTime U :=
  ⟨f p.c0,f p.c1,f p.c2⟩

private theorem i3_three_read_map (f : R→+*U) (B C D : ℕ→R)
    (w : List (Option (QuadraticI3ExplicitMark R))) (j : ℕ) :
    i3_three_map f (quadraticI3ThreeTimeRead B C D w j)=
      quadraticI3ThreeTimeRead (fun k=>f (B k)) (fun k=>f (C k)) (fun k=>f (D k))
        (w.map (Option.map (quadraticI3ExplicitMarkMap f))) j := by
  induction w generalizing j with
  | nil=>rfl
  | cons p w ih=>
    have h0 (k : ℕ) := congrArg (fun r : QuadraticI3ThreeTime U=>r.c0) (ih k)
    have h1 (k : ℕ) := congrArg (fun r : QuadraticI3ThreeTime U=>r.c1) (ih k)
    have h2 (k : ℕ) := congrArg (fun r : QuadraticI3ThreeTime U=>r.c2) (ih k)
    simp only [i3_three_map] at h0 h1 h2
    cases p <;>
      simp only [List.map_cons,Option.map_none,Option.map_some,quadraticI3ThreeTimeRead,
        quadraticI3ThreeTimeStep,quadraticI3ExplicitMarkMap,i3_three_map,
        map_sub,map_mul,map_natCast,h0,h1,h2]

private theorem i3_eo_three_map (f : R→+*U) (m n l Q2 Lx Lz P F : R) (a b : Pair R) (h : Fin 3→R) :
    let e:=quadraticI3ExplicitEOThree m n l Q2 Lx Lz P F a b h
    (i3_three_map f e.1,i3_three_map f e.2)=
      quadraticI3ExplicitEOThree (f m) (f n) (f l) (f Q2) (f Lx) (f Lz) (f P) (f F)
        (archiveMapPair f a) (archiveMapPair f b) (fun i=>f (h i)) := by
  let w:=quadraticI3ExplicitWord4 a b Lx Lz P F
  let w':=quadraticI3ExplicitWord4 (archiveMapPair f a) (archiveMapPair f b) (f Lx) (f Lz) (f P) (f F)
  let B:=quadraticI3ExplicitHead0 h
  let C:=fun j=>h 1*(mass (j+2):R)
  let D:=fun j=>h 0*(mass (j+1):R)
  let B':=quadraticI3ExplicitHead0 (fun j=>f (h j))
  let C':=fun j=>f (h 1)*(mass (j+2):U)
  let D':=fun j=>f (h 0)*(mass (j+1):U)
  let T0:=fun j=>B (j+1)
  let T1:=fun j=>C (j+1)-B j
  let T2:=fun j=>D (j+1)-C j
  let T0':=fun j=>B' (j+1)
  let T1':=fun j=>C' (j+1)-B' j
  let T2':=fun j=>D' (j+1)-C' j
  let e (j : ℕ):=quadraticI3ThreeTimeRead B C D w j
  let e' (j : ℕ):=quadraticI3ThreeTimeRead B' C' D' w' j
  let o:=quadraticI3ThreeTimeRead T0 T1 T2 w 0
  let o':=quadraticI3ThreeTimeRead T0' T1' T2' w' 0
  have hw : w.map (Option.map (quadraticI3ExplicitMarkMap f))=w' := by
    simp only [w,w',quadraticI3ExplicitWord4,List.map_cons,List.map_nil,Option.map_some,
      quadraticI3ExplicitMarkMap,archiveMapPair,map_zero,map_sub,map_mul,map_ofNat]
  have hB (j : ℕ) : f (B j)=B' j := by simp only [B,B',quadraticI3ExplicitHead0,map_mul,map_ofNat,map_natCast]
  have hC (j : ℕ) : f (C j)=C' j := by simp only [C,C',map_mul,map_natCast]
  have hD (j : ℕ) : f (D j)=D' j := by simp only [D,D',map_mul,map_natCast]
  have ht0 : (fun j=>f (T0 j))=T0' := by
    funext j
    exact hB (j+1)
  have ht1 : (fun j=>f (T1 j))=T1' := by
    funext j
    simp only [T1,T1',map_sub,hB,hC]
  have ht2 : (fun j=>f (T2 j))=T2' := by
    funext j
    simp only [T2,T2',map_sub,hC,hD]
  have ee (j : ℕ) : i3_three_map f (e j)=e' j := by
    change _=quadraticI3ThreeTimeRead B' C' D' w' j
    rw [←funext hB,←funext hC,←funext hD,←hw]
    exact i3_three_read_map f B C D w j
  have oo : i3_three_map f o=o' := by
    change _=quadraticI3ThreeTimeRead T0' T1' T2' w' 0
    rw [←ht0,←ht1,←ht2,←hw]
    exact i3_three_read_map f T0 T1 T2 w 0
  have e0 (j : ℕ) : f (e j).c0=(e' j).c0 := congrArg (fun p : QuadraticI3ThreeTime U=>p.c0) (ee j)
  have e1 (j : ℕ) : f (e j).c1=(e' j).c1 := congrArg (fun p : QuadraticI3ThreeTime U=>p.c1) (ee j)
  have e2 (j : ℕ) : f (e j).c2=(e' j).c2 := congrArg (fun p : QuadraticI3ThreeTime U=>p.c2) (ee j)
  have o0 : f o.c0=o'.c0 := congrArg (fun p : QuadraticI3ThreeTime U=>p.c0) oo
  have o1 : f o.c1=o'.c1 := congrArg (fun p : QuadraticI3ThreeTime U=>p.c1) oo
  have o2 : f o.c2=o'.c2 := congrArg (fun p : QuadraticI3ThreeTime U=>p.c2) oo
  let k:= -(m*l)
  let k':=n*l+m*Q2
  let K0:= -(f m*f l)
  let K1:=f n*f l+f m*f Q2
  change (i3_three_map f ⟨l*((e 1).c0-(e 0).c0),l*((e 1).c1-(e 0).c1)+Q2*(e 0).c0,
        l*((e 1).c2-(e 0).c2)+Q2*(e 0).c1⟩,
      i3_three_map f ⟨k*o.c0,k*o.c1+k'*o.c0,k*o.c2+k'*o.c1⟩)=
    (⟨(f l)*((e' 1).c0-(e' 0).c0),(f l)*((e' 1).c1-(e' 0).c1)+(f Q2)*(e' 0).c0,
        (f l)*((e' 1).c2-(e' 0).c2)+(f Q2)*(e' 0).c1⟩,
      ⟨K0*o'.c0,K0*o'.c1+K1*o'.c0,K0*o'.c2+K1*o'.c1⟩)
  simp only [i3_three_map,k,k',K0,K1,map_mul,map_add,map_sub,map_neg,e0,e1,e2,o0,o1,o2]

theorem quadratic_I3_explicit_Z_slope_map (f : R→+*U) (m n l Q2 Lx Lz P F : R) (a b : Pair R) (h : Fin 3→R) :
    f (quadraticI3ExplicitZSlope m n l Q2 Lx Lz P F a b h)=
      quadraticI3ExplicitZSlope (f m) (f n) (f l) (f Q2) (f Lx) (f Lz) (f P) (f F)
        (archiveMapPair f a) (archiveMapPair f b) (fun j=>f (h j)) := by
  have e:=i3_eo_three_map f m n l Q2 Lx Lz P F a b h
  have e0:=congrArg (fun a : QuadraticI3ThreeTime U×QuadraticI3ThreeTime U=>a.1.c0) e
  have e1:=congrArg (fun a : QuadraticI3ThreeTime U×QuadraticI3ThreeTime U=>a.1.c1) e
  have e2:=congrArg (fun a : QuadraticI3ThreeTime U×QuadraticI3ThreeTime U=>a.1.c2) e
  have o1:=congrArg (fun a : QuadraticI3ThreeTime U×QuadraticI3ThreeTime U=>a.2.c1) e
  have o2:=congrArg (fun a : QuadraticI3ThreeTime U×QuadraticI3ThreeTime U=>a.2.c2) e
  simp only [i3_three_map] at e0 e1 e2 o1 o2
  simp only [quadraticI3ExplicitZSlope,map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,e0,e1,e2,o1,o2]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
