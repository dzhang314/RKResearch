module

public import Init

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthSevenBilateralThirteen

structure Test where
  p : Nat
  g : Nat
  x : Nat
  y : Nat
  L : Nat
  marked : Nat
  shorter : Nat
  start : List Nat
  back : List Nat
  vals : List (List (List Nat))
  target : List Nat
def dot3 (p : Nat) (a b : List Nat) := (List.zipWith (·*·) a b).foldl (·+·) 0 % p
def valid (z : Test) : Bool :=
  let p := z.p; let a := z.start; let b := z.back
  let seen := z.vals.map (fun M => dot3 p a (M.map (fun row => dot3 p row b)))
  z.L != 0 && (z.marked+p^2-z.x*z.shorter + a[2]!*z.L)%p==0 &&
    (z.marked+p^2-((1+p-z.y)%p)*z.shorter + b[2]!*z.L)%p==0 && seen==z.target
def controls : List Test := [
⟨59,46,55,5,21,17,27,[1,4,39],[58,5,39],[[[51,33,42],[33,7,37],[54,37,27]],[[4,42,17],[54,37,27],[10,27,21]],[[1,51,45],[51,33,42],[57,54,43]]],[18,0,9]⟩,
⟨61,44,29,11,10,52,29,[1,32,24],[60,11,39],[[[0,39,51],[39,17,50],[60,50,29]],[[49,51,52],[60,50,29],[38,29,10]],[[11,0,37],[0,39,51],[46,60,45]]],[0,0,0]⟩,
⟨61,44,51,33,10,52,29,[1,10,39],[60,33,24],[[[0,39,51],[39,17,50],[60,50,29]],[[49,51,52],[60,50,29],[38,29,10]],[[11,0,37],[0,39,51],[46,60,45]]],[0,0,0]⟩,
⟨61,27,15,38,5,19,28,[1,46,7],[60,38,33],[[[23,10,12],[10,20,60],[48,60,28]],[[42,12,19],[48,60,28],[9,28,5]],[[60,23,15],[23,10,12],[51,48,14]]],[12,0,47]⟩,
⟨61,27,24,47,5,19,28,[1,37,33],[60,47,7],[[[23,10,12],[10,20,60],[48,60,28]],[[42,12,19],[48,60,28],[9,28,5]],[[60,23,15],[23,10,12],[51,48,14]]],[12,0,26]⟩,
⟨53,7,49,5,45,35,34,[1,4,28],[52,5,28],[[[2,3,40],[3,6,42],[2,42,34]],[[43,40,35],[2,42,34],[52,34,45]],[[28,2,43],[2,3,40],[5,2,17]]],[0,0,0]⟩]
theorem CheckSixDelayedControls : controls.length=6 ∧ controls.all valid = true ∧
    (controls.filter (fun z => z.target==[0,0,0])).length=3 := by decide
end RKCert.Portable.SDIRK8DepthSevenBilateralThirteen
#print axioms RKCert.Portable.SDIRK8DepthSevenBilateralThirteen.CheckSixDelayedControls
