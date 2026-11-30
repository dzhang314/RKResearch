module

public import RefCore

@[expose] public section
namespace ERKPhysical
namespace Cards
def second (o : Arithmetic α) (x z : α) : List α→List α
  | [] => [z]
  | y::ys=>o.add z (o.neg (o.mul x y))::second o x y ys
def addRoot (o : Arithmetic α) (x : α) : List α→List α
  | []=>[]
  | z::zs=>o.mul (o.neg x) z::second o x z zs
def poly (o : Arithmetic α) (xs : List α) := xs.foldl (fun p x=>addRoot o x p) [o.lit 1 1]
def ev (o : Arithmetic α) (x : α) : List α→α
  | []=>o.lit 0 1
  | a::as=>o.add a (o.mul x (ev o x as))
def simpleMoment (o : Arithmetic α) (i : Nat) := o.lit 1 ((i+1)*(i+2))
def bm (o : Arithmetic α) (acc : α) (j : Nat) : List α→α
  | []=>acc
  | a::as=>bm o (o.add acc (o.mul a (simpleMoment o j))) (j+1) as
def leaveOut (xs : List α) (i : Nat) := xs.take i ++ xs.drop (i+1)
def weight [Inhabited α] (o : Arithmetic α) (xs : List α) (i : Nat) :=
  let cs:=poly o (leaveOut xs i)
  o.mul (o.inv (ev o xs[i]! cs)) (bm o (o.lit 0 1) 0 cs)
end Cards
end ERKPhysical
