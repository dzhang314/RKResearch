module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0DeckTransport
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! A cubic divisibility of the two original raw cofactors pays
the full marked-deck factor: no extra cofactor read, ratio, or
cancellation. A determinant scaling is intentionally a separate leaf. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Deck
open SmallProjectiveCubicCut ArchiveQ0 VerticalCenter2Suffix
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ReducedDeck

variable {R : Type*} [CommRing R]

def cubeWitnessRaw (h0 h1 : R) : Fin 4→R := ![h0,h1,0,0]

def centerZeroCubeDeck (g u v h0 h1 : R) : Fin 6→Pair R :=
  let p:=archiveRawReducedDeck g u v
  let r:=archiveRawNormalizedR g u v
  let q1:=g*rearGuard u*h1+cut g u*h0
  let q2:=g*((v-1)^2*(v-2))*r 2+cut g v*h0
  ![p 0,p 1,⟨q1,h0⟩,p 3,reducedMiddle g u v (cubeWitnessRaw h0 h1) false,⟨h0-q2,h0⟩]

private theorem cube_vector_eq (s : R) (a b c d e f x y z : Pair R)
    (hc : c=archiveScalePair s x) (he : e=archiveScalePair s y)
    (hf : f=archiveScalePair s z) :
    (![a,b,c,d,e,f] : Fin 6→Pair R)=rescaleDeck s ![a,b,x,d,y,z] := by
  let p : Fin 6→Pair R:=![a,b,c,d,e,f]
  let q : Fin 6→Pair R:=![a,b,x,d,y,z]
  have one (t : Pair R) : archiveScalePair (1:R) t=t := by
    cases t
    simp [archiveScalePair]
  have h0 : p 0=rescaleDeck s q 0 := by
    change a=archiveScalePair (s^0) a
    rw [pow_zero,one]
  have h1 : p 1=rescaleDeck s q 1 := by
    change b=archiveScalePair (s^0) b
    rw [pow_zero,one]
  have h2 : p 2=rescaleDeck s q 2 := by
    change c=archiveScalePair (s^1) x
    rwa [pow_one]
  have h3 : p 3=rescaleDeck s q 3 := by
    change d=archiveScalePair (s^0) d
    rw [pow_zero,one]
  have h4 : p 4=rescaleDeck s q 4 := by
    change e=archiveScalePair (s^1) y
    rwa [pow_one]
  have h5 : p 5=rescaleDeck s q 5 := by
    change f=archiveScalePair (s^1) z
    rwa [pow_one]
  change p=rescaleDeck s q
  funext j
  fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5

private theorem cube_clock_two (s g u : R) (r : Fin 4→R) (h0 h1 : R)
    (e0 : r 0=s*h0) (e1 : r 1=s*h1) :
    (⟨g*rearGuard u*r 1+cut g u*r 0,r 0⟩:Pair R)=
      archiveScalePair s ⟨g*rearGuard u*h1+cut g u*h0,h0⟩ := by
  rw [e0,e1]
  simp only [archiveScalePair]
  congr 1
  ring

private theorem cube_clock_five (g v : R) (r : Fin 4→R) (h0 : R) (e0 : r 0=v^3*h0) :
    (⟨r 0-(g*rearGuard v*r 2+cut g v*r 0),r 0⟩:Pair R)=
      archiveScalePair (v^3) ⟨h0-(g*((v-1)^2*(v-2))*r 2+cut g v*h0),h0⟩ := by
  rw [e0]
  simp only [archiveScalePair,rearGuard]
  congr 1
  ring

private theorem cube_middle_four (s g u v : R) (r : Fin 4→R) (h0 h1 : R)
    (e0 : r 0=s*h0) (e1 : r 1=s*h1) :
    reducedMiddle g u v r false=
      archiveScalePair s (reducedMiddle g u v (cubeWitnessRaw h0 h1) false) := by
  let t:=cubeWitnessRaw h0 h1
  have f : reducedFrontWedge g u r=scaleKernel s (reducedFrontWedge g u t) := by
    funext i j
    change r 0*J g u i j-r 1*W g u i j=s*(h0*J g u i j-h1*W g u i j)
    rw [e0,e1]
    ring
  have read (w : List (Option R)) : reducedRightRead g u v r w=s*reducedRightRead g u v t w := by
    simp only [reducedRightRead,f,rightCross,ExteriorPencil.contract,scaleKernel]
    ring
  change (⟨reducedRightRead g u v r [some 0],reducedRightRead g u v r []⟩:Pair R)=
    ⟨s*reducedRightRead g u v t [some 0],s*reducedRightRead g u v t []⟩
  rw [read [some 0],read []]

private def assembleCubeDeck (g u v : R) (r : Fin 4→R) (h0 h1 : R) : Fin 6→Pair R :=
  let p:=reducedClockDeck g u v r
  let q1:=g*rearGuard u*h1+cut g u*h0
  let q2:=g*((v-1)^2*(v-2))*r 2+cut g v*h0
  ![p 0,p 1,⟨q1,h0⟩,p 3,reducedMiddle g u v (cubeWitnessRaw h0 h1) false,⟨h0-q2,h0⟩]

private theorem assemble_cube_deck_exact (g u v : R) (r : Fin 4→R) (h0 h1 : R)
    (e0 : r 0=v^3*h0) (e1 : r 1=v^3*h1) :
    reducedClockDeck g u v r=rescaleDeck (v^3) (assembleCubeDeck g u v r h0 h1) := by
  let a:=(⟨g*(1+u),1⟩:Pair R)
  let b:=(⟨g*(1+2*u),1⟩:Pair R)
  let d:=reducedMiddle g u v r true
  let c:=(⟨g*rearGuard u*r 1+cut g u*r 0,r 0⟩:Pair R)
  let e:=reducedMiddle g u v r false
  let f:=(⟨r 0-(g*rearGuard v*r 2+cut g v*r 0),r 0⟩:Pair R)
  let x:=(⟨g*rearGuard u*h1+cut g u*h0,h0⟩:Pair R)
  let y:=reducedMiddle g u v (cubeWitnessRaw h0 h1) false
  let z:=(⟨h0-(g*((v-1)^2*(v-2))*r 2+cut g v*h0),h0⟩:Pair R)
  have orig : reducedClockDeck g u v r=![a,b,c,d,e,f] := rfl
  have repr : assembleCubeDeck g u v r h0 h1=![a,b,x,d,y,z] := rfl
  rw [orig,repr]
  exact cube_vector_eq (v^3) a b c d e f x y z
    (cube_clock_two (v^3) g u r h0 h1 e0 e1)
    (cube_middle_four (v^3) g u v r h0 h1 e0 e1)
    (cube_clock_five g v r h0 e0)

theorem center_zero_actual_deck_cube_scale (g u v h0 h1 : R)
    (e0 : archiveRawNormalizedR g u v 0=v^3*h0)
    (e1 : archiveRawNormalizedR g u v 1=v^3*h1) :
    archiveRawReducedDeck g u v=rescaleDeck (v^3) (centerZeroCubeDeck g u v h0 h1) := by
  exact assemble_cube_deck_exact g u v (archiveRawNormalizedR g u v) h0 h1 e0 e1

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Deck
