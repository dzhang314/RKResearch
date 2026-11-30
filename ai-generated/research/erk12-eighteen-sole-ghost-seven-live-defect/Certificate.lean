module

public import Init

@[expose] public section

namespace RKResearch.ERK12SoleGhostSevenLiveDefect

def L : List Int := [1,-42,420,-1680,3150,-2772,924]
def D : List Int := [-1,20,-120,300,-330,132]
def XD : List Int := 0::D
def basisPolys : List (List Int) := [L,D,XD]
def cf (p : List Int) (n : Nat) : Int := p[n]?.getD 0
def value (p : List Int) (x : Int) : Int :=
  (p.zipIdx.foldl (fun a (z,n) => a+z*x^n) 0)

def roots : List Int := [52,81,91,101,130]

theorem ratioGuard :
    roots.Nodup ∧ ((roots.map (fun x => value D x % 181)) = [0,0,0,0,0]) ∧
    (132 % (181 : Int) ≠ 0) ∧
    (roots.all (fun x => roots.all (fun y => (3*x-4*y) % 181 != 0)) = true)
    := by decide

def padd (p q : List Int) : List Int :=
  (List.range (max p.length q.length)).map (fun i => cf p i+cf q i)
def coeffScale (a : Int) : List Int → List Int
  | [] => []
  | x::xs => (a*x)::coeffScale a xs
def diff (p q : List Int) : List Int := padd p (coeffScale (-1) q)
def pmul (p q : List Int) : List Int :=
  (List.range (p.length+q.length-1)).map fun n =>
    (List.range (n+1)).foldl (fun a i => a+cf p i * cf q (n-i)) 0

def rowE (n : Int) : List (List Int) :=
  basisPolys.map (fun f => (List.range 7).map (fun k => cf f k*4^(6-k)*n^k))

def ab : Nat → Int × Int
  | 0 => (1,0)
  | k+1 => let (a,b) := ab k; (-3*b,10*a+12*b)

def rowR0 : List (List Int) :=
  basisPolys.map (fun f => (List.range 7).map
    (fun k => cf f k*10^(6-k)*(ab k).1))
def rowR1 : List (List Int) :=
  basisPolys.map (fun f => (List.range 6).map
    (fun i => let k := i+1; cf f k*10^(6-k)*(ab k).2))

def det (a b c : List (List Int)) : List Int :=
  let g := fun (f : List (List Int)) i => f[i]?.getD []
  padd
    (diff
      (pmul (g a 0) (diff (pmul (g b 1) (g c 2)) (pmul (g b 2) (g c 1))))
      (pmul (g a 1) (diff (pmul (g b 0) (g c 2)) (pmul (g b 2) (g c 0)))))
    (pmul (g a 2) (diff (pmul (g b 0) (g c 1)) (pmul (g b 1) (g c 0))))

def p : List Int :=
  [35000,-693000,6306300,-34631940,126534222,-321275340,577673622,
   -737952930,662573439,-406590030,161363664,-37047780,3704778]
def q : List Int :=
  [4480000,-78624000,637358400,-3134995920,10301227596,-23596957584,
   38395685448,-44539129800,36462457152,-20504262240,7503185844,
   -1600464096,150043509]

theorem degreeGuardLeft :
    det (rowE 4) rowR0 rowR1 = [0,0] ++ coeffScale (-1638400000000) p ++ [0,0,0]
    := by decide

theorem degreeGuardRight :
    det (rowE 3) rowR0 rowR1 = [0,0] ++ coeffScale 4800000000 q ++ [0,0,0]
    := by decide

def aa : List Int := [-2,-5,2,-2,4,-1,0,-5,2,5,-1,-2]
def bb : List Int := [-6,3,6,-6,0,4,-6,6,4,-5,3,-3]

theorem degreePreservingBezout :
    (cf p 12 % 13,cf q 12 % 13) = (12,5) ∧
    (padd (pmul aa p) (pmul bb q)).map (fun x => x%13) = 1::List.replicate 23 0
    := by decide

end RKResearch.ERK12SoleGhostSevenLiveDefect

#print axioms RKResearch.ERK12SoleGhostSevenLiveDefect.ratioGuard
#print axioms RKResearch.ERK12SoleGhostSevenLiveDefect.degreeGuardLeft
#print axioms RKResearch.ERK12SoleGhostSevenLiveDefect.degreeGuardRight
#print axioms RKResearch.ERK12SoleGhostSevenLiveDefect.degreePreservingBezout
