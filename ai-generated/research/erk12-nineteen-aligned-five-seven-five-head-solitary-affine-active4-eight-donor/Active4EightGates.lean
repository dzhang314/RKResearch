module
public import Init

@[expose] public section

namespace ERK12.FiveHeadActive4Eight

structure P4 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq

def pZero : P4 := ⟨0,0,0,0⟩
def pOne : P4 := ⟨1,0,0,0⟩

def pAdd (a b : P4) : P4 :=
  ⟨(a.a+b.a)%479,(a.b+b.b)%479,(a.c+b.c)%479,(a.d+b.d)%479⟩

def pSub (a b : P4) : P4 :=
  ⟨(a.a-b.a)%479,(a.b-b.b)%479,(a.c-b.c)%479,(a.d-b.d)%479⟩

-- Polynomial multiplication modulo p^4 + h.d*p^3 + h.c*p^2 + h.b*p + h.a.
def pMul (h u v : P4) : P4 :=
  let r6 := (u.d*v.d)%479
  let r5 := (u.c*v.d+u.d*v.c-h.d*r6)%479
  let r4 := (u.b*v.d+u.c*v.c+u.d*v.b-h.c*r6-h.d*r5)%479
  ⟨(u.a*v.a-h.a*r4)%479,
   (u.a*v.b+u.b*v.a-h.a*r5-h.b*r4)%479,
   (u.a*v.c+u.b*v.b+u.c*v.a-h.a*r6-h.b*r5-h.c*r4)%479,
   (u.a*v.d+u.b*v.c+u.c*v.b+u.d*v.a-h.b*r6-h.c*r5-h.d*r4)%479⟩

structure X3 where
  a : P4
  b : P4
  c : P4
deriving DecidableEq

def xAdd (a b : X3) : X3 :=
  ⟨pAdd a.a b.a,pAdd a.b b.b,pAdd a.c b.c⟩
def xSub (a b : X3) : X3 :=
  ⟨pSub a.a b.a,pSub a.b b.b,pSub a.c b.c⟩

-- Second monic reduction, modulo the cubic in X.
def xMul (h : P4) (c u v : X3) : X3 :=
  let r4 := pMul h u.c v.c
  let r3 := pSub (pAdd (pMul h u.b v.c) (pMul h u.c v.b)) (pMul h c.c r4)
  ⟨pSub (pMul h u.a v.a) (pMul h c.a r3),
   pSub (pSub (pAdd (pMul h u.a v.b) (pMul h u.b v.a))
     (pMul h c.a r4)) (pMul h c.b r3),
   pSub (pSub (pAdd (pAdd (pMul h u.a v.c) (pMul h u.b v.b)) (pMul h u.c v.a))
     (pMul h c.b r4)) (pMul h c.c r3)⟩

structure Y2 where
  a : X3
  b : X3
deriving DecidableEq

-- Last reduction modulo the monic Y divided difference of the cubic.
def mul (h : P4) (c : X3) (u v : Y2) : Y2 :=
  let a := xMul h c u.a v.a
  let b := xAdd (xMul h c u.a v.b) (xMul h c u.b v.a)
  let d := xMul h c u.b v.b
  ⟨xSub a (xMul h c d ⟨c.b,c.c,pOne⟩),
   xSub b (xMul h c d ⟨c.c,pOne,pZero⟩)⟩

def one : Y2 := ⟨⟨pOne,pZero,pZero⟩,⟨pZero,pZero,pZero⟩⟩

theorem determinantProducts :
    ((84*381*448*135*83 : Int)%479 =414) ∧
    ((331*231*154*34*262 : Int)%479=464) ∧
    ((219*27*126*221*421 : Int)%479=161) ∧
    ((159*305*200*191*218 : Int)%479=384) := by decide

theorem trueGrades : 4+1=5 ∧ 3+1=4 ∧ 4+1≤5 := by decide

theorem residualUnit1 :
    mul ⟨22,314,231,457⟩ ⟨⟨157,355,468,240⟩,⟨313,229,311,40⟩,⟨227,451,35,202⟩⟩
      ⟨⟨⟨472,351,22,274⟩,⟨22,25,48,397⟩,⟨390,405,258,475⟩⟩,⟨⟨355,331,295,217⟩,⟨105,5,65,291⟩,⟨335,467,29,127⟩⟩⟩
      ⟨⟨⟨30,321,234,77⟩,⟨440,378,74,435⟩,⟨154,180,98,215⟩⟩,⟨⟨412,438,472,455⟩,⟨14,36,368,323⟩,⟨7,16,373,310⟩⟩⟩ = one := by decide

theorem residualUnit2 :
    mul ⟨135,464,250,1⟩ ⟨⟨232,125,240,240⟩,⟨112,323,372,166⟩,⟨352,314,449,321⟩⟩
      ⟨⟨⟨335,85,302,93⟩,⟨109,335,3,13⟩,⟨471,460,137,164⟩⟩,⟨⟨85,342,167,170⟩,⟨29,199,233,77⟩,⟨327,24,435,90⟩⟩⟩
      ⟨⟨⟨248,458,398,310⟩,⟨336,453,9,346⟩,⟨324,364,391,81⟩⟩,⟨⟨452,374,386,369⟩,⟨376,441,326,261⟩,⟨9,223,271,44⟩⟩⟩ = one := by decide

theorem residualUnit3 :
    mul ⟨421,339,63,285⟩ ⟨⟨409,271,382,240⟩,⟨361,248,218,214⟩,⟨159,258,289,184⟩⟩
      ⟨⟨⟨83,128,458,284⟩,⟨418,280,179,100⟩,⟨362,445,13,123⟩⟩,⟨⟨124,171,147,366⟩,⟨438,339,3,212⟩,⟨86,239,289,119⟩⟩⟩
      ⟨⟨⟨96,266,295,117⟩,⟨407,297,307,157⟩,⟨467,305,231,288⟩⟩,⟨⟨273,107,83,147⟩,⟨420,378,392,210⟩,⟨209,1,247,343⟩⟩⟩ = one := by decide

theorem residualUnit4 :
    mul ⟨423,399,72,90⟩ ⟨⟨439,36,45,240⟩,⟨394,24,124,468⟩,⟨182,465,31,55⟩⟩
      ⟨⟨⟨215,423,37,216⟩,⟨407,139,288,285⟩,⟨406,464,269,43⟩⟩,⟨⟨412,272,146,244⟩,⟨110,409,310,43⟩,⟨386,163,343,33⟩⟩⟩
      ⟨⟨⟨54,270,306,124⟩,⟨62,235,75,458⟩,⟨381,438,155,347⟩⟩,⟨⟨259,101,454,430⟩,⟨184,60,193,341⟩,⟨475,201,454,231⟩⟩⟩ = one := by decide

theorem residualUnit5 :
    mul ⟨335,265,440,113⟩ ⟨⟨372,220,296,240⟩,⟨76,207,302,231⟩,⟨273,40,54,219⟩⟩
      ⟨⟨⟨25,220,363,228⟩,⟨125,62,157,41⟩,⟨351,461,470,202⟩⟩,⟨⟨135,107,171,1⟩,⟨385,278,393,202⟩,⟨86,224,207,149⟩⟩⟩
      ⟨⟨⟨424,422,88,222⟩,⟨102,196,105,195⟩,⟨251,221,462,118⟩⟩,⟨⟨346,402,232,6⟩,⟨312,180,460,166⟩,⟨47,478,407,318⟩⟩⟩ = one := by decide

end ERK12.FiveHeadActive4Eight
