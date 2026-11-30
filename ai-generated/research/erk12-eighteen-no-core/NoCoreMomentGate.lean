module

public import Init

@[expose] public section
namespace RKCert.ERK12EighteenNoCore

abbrev Coeff := Nat → Int
def ofList (xs : List Int) : Coeff := fun k => (xs[k]?).getD 0
def add (f g : Coeff) : Coeff := fun k => f k + g k
def sub (f g : Coeff) : Coeff := fun k => f k - g k
def scale (a : Int) (f : Coeff) : Coeff := fun k => a * f k
def mul (f g : Coeff) : Coeff :=
  fun k => (List.range (k+1)).foldl (fun s i => s + f i * g (k-i)) 0
def det (a b c d e f g h i : Coeff) : Coeff :=
  add (sub (mul a (sub (mul e i) (mul f h)))
           (mul b (sub (mul d i) (mul f g))))
      (mul c (sub (mul d h) (mul e g)))
def Q : Coeff := ofList [36,-200,435,-420,150]
def momentDet : Coeff :=
  det (ofList [0,0,30]) (ofList [0,0,0,20]) (ofList [0,0,0,0,15])
      (ofList [20,-30]) (ofList [15,-20]) (ofList [12,-15])
      (ofList [15,-20]) (ofList [12,-15]) (ofList [10,-12])

-- Each row of primitive values was multiplied by 60.
theorem clearedMomentTable :
    (List.range 7).map momentDet = [0,0,180,-1000,2175,-2100,750] := by
  decide

def positive : Coeff :=
  let Z := ofList [-7,10]
  let A := sub (mul Z Z) (ofList [5])
  let D := sub (scale 9 Z) (ofList [13])
  add (add (scale 27 (mul A A)) (scale 2 (mul D D))) (ofList [976])

theorem positiveTable :
    (List.range 5).map positive = (List.range 5).map (scale 1800 Q) := by
  decide

end RKCert.ERK12EighteenNoCore
