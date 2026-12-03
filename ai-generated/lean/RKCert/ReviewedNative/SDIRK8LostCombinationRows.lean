module

public import RKCert.ReviewedNative.IntegerPackedExprEquality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing
def rowWith {R : Type*} (op mp : R→R→R) (nil : R) (l u p v : ℕ→R) : ℕ→R
  | 0 => (op (mp (l 0) (u 0)) (mp (p 0) (v 0)))
  | 1 => (op (mp (l 0) (u 1)) (op (mp (l 1) (u 0)) (op (mp (p 0) (v 1)) (mp (p 1) (v 0)))))
  | 2 => (op (mp (l 0) (u 2)) (op (mp (l 1) (u 1)) (op (mp (l 2) (u 0)) (op (mp (p 0) (v 2)) (op (mp (p 1) (v 1)) (mp (p 2) (v 0)))))))
  | 3 => (op (mp (l 0) (u 3)) (op (mp (l 1) (u 2)) (op (mp (l 2) (u 1)) (op (mp (l 3) (u 0)) (op (mp (p 1) (v 2)) (op (mp (p 2) (v 1)) (mp (p 3) (v 0))))))))
  | 4 => (op (mp (l 0) (u 4)) (op (mp (l 1) (u 3)) (op (mp (l 2) (u 2)) (op (mp (l 3) (u 1)) (op (mp (p 2) (v 2)) (op (mp (p 3) (v 1)) (mp (p 4) (v 0))))))))
  | 5 => (op (mp (l 0) (u 5)) (op (mp (l 1) (u 4)) (op (mp (l 2) (u 3)) (op (mp (l 3) (u 2)) (op (mp (p 3) (v 2)) (op (mp (p 4) (v 1)) (mp (p 5) (v 0))))))))
  | 6 => (op (mp (l 0) (u 6)) (op (mp (l 1) (u 5)) (op (mp (l 2) (u 4)) (op (mp (l 3) (u 3)) (op (mp (p 4) (v 2)) (op (mp (p 5) (v 1)) (mp (p 6) (v 0))))))))
  | 7 => (op (mp (l 0) (u 7)) (op (mp (l 1) (u 6)) (op (mp (l 2) (u 5)) (op (mp (l 3) (u 4)) (op (mp (p 5) (v 2)) (op (mp (p 6) (v 1)) (mp (p 7) (v 0))))))))
  | 8 => (op (mp (l 0) (u 8)) (op (mp (l 1) (u 7)) (op (mp (l 2) (u 6)) (op (mp (l 3) (u 5)) (op (mp (p 6) (v 2)) (op (mp (p 7) (v 1)) (mp (p 8) (v 0))))))))
  | 9 => (op (mp (l 1) (u 8)) (op (mp (l 2) (u 7)) (op (mp (l 3) (u 6)) (op (mp (p 7) (v 2)) (op (mp (p 8) (v 1)) (mp (p 9) (v 0)))))))
  | 10 => (op (mp (l 2) (u 8)) (op (mp (l 3) (u 7)) (op (mp (p 8) (v 2)) (mp (p 9) (v 1)))))
  | 11 => (op (mp (l 3) (u 8)) (mp (p 9) (v 2)))
  | _ => nil

def rowValue {K : Type*} [CommRing K] (l u p v : ℕ→K) := rowWith (·+·) (·*·) 0 l u p v

def wordRow (l u p v : ℕ→ZP) := rowWith Expr.plus Expr.times (.atom [])
  (fun j=>.atom (l j)) (fun j=>.atom (u j)) (fun j=>.atom (p j)) (fun j=>.atom (v j))

def values {K : Type*} [CommRing K] (g : K) (l : ℕ→ZP) : ℕ→K := fun i=>eval (l i) g


theorem rowSpec0 {K : Type*} [CommRing K] (g : K) (l u p v : ℕ→ZP) :
    read g (wordRow l u p v 0)=rowValue (values g l) (values g u) (values g p) (values g v) 0 := rfl

theorem rowSpec1 {K : Type*} [CommRing K] (g : K) (l u p v : ℕ→ZP) :
    read g (wordRow l u p v 1)=rowValue (values g l) (values g u) (values g p) (values g v) 1 := rfl

theorem rowSpec2 {K : Type*} [CommRing K] (g : K) (l u p v : ℕ→ZP) :
    read g (wordRow l u p v 2)=rowValue (values g l) (values g u) (values g p) (values g v) 2 := rfl

theorem rowSpec3 {K : Type*} [CommRing K] (g : K) (l u p v : ℕ→ZP) :
    read g (wordRow l u p v 3)=rowValue (values g l) (values g u) (values g p) (values g v) 3 := rfl

theorem rowSpec4 {K : Type*} [CommRing K] (g : K) (l u p v : ℕ→ZP) :
    read g (wordRow l u p v 4)=rowValue (values g l) (values g u) (values g p) (values g v) 4 := rfl

theorem rowSpec5 {K : Type*} [CommRing K] (g : K) (l u p v : ℕ→ZP) :
    read g (wordRow l u p v 5)=rowValue (values g l) (values g u) (values g p) (values g v) 5 := rfl

theorem rowSpec6 {K : Type*} [CommRing K] (g : K) (l u p v : ℕ→ZP) :
    read g (wordRow l u p v 6)=rowValue (values g l) (values g u) (values g p) (values g v) 6 := rfl

theorem rowSpec7 {K : Type*} [CommRing K] (g : K) (l u p v : ℕ→ZP) :
    read g (wordRow l u p v 7)=rowValue (values g l) (values g u) (values g p) (values g v) 7 := rfl

theorem rowSpec8 {K : Type*} [CommRing K] (g : K) (l u p v : ℕ→ZP) :
    read g (wordRow l u p v 8)=rowValue (values g l) (values g u) (values g p) (values g v) 8 := rfl

theorem rowSpec9 {K : Type*} [CommRing K] (g : K) (l u p v : ℕ→ZP) :
    read g (wordRow l u p v 9)=rowValue (values g l) (values g u) (values g p) (values g v) 9 := rfl

theorem rowSpecA {K : Type*} [CommRing K] (g : K) (l u p v : ℕ→ZP) :
    read g (wordRow l u p v 10)=rowValue (values g l) (values g u) (values g p) (values g v) 10 := rfl

theorem rowSpecB {K : Type*} [CommRing K] (g : K) (l u p v : ℕ→ZP) :
    read g (wordRow l u p v 11)=rowValue (values g l) (values g u) (values g p) (values g v) 11 := rfl
def hor3 {K : Type*} [CommRing K] (x : K) (p : ℕ→K) := p 0+x*(p 1+x*(p 2))
def hor4 {K : Type*} [CommRing K] (x : K) (p : ℕ→K) := p 0+x*(p 1+x*(p 2+x*(p 3)))
def hor9 {K : Type*} [CommRing K] (x : K) (p : ℕ→K) := p 0+x*(p 1+x*(p 2+x*(p 3+x*(p 4+x*(p 5+x*(p 6+x*(p 7+x*(p 8))))))))
def hor10 {K : Type*} [CommRing K] (x : K) (p : ℕ→K) := p 0+x*(p 1+x*(p 2+x*(p 3+x*(p 4+x*(p 5+x*(p 6+x*(p 7+x*(p 8+x*(p 9)))))))))
def hor12 {K : Type*} [CommRing K] (x : K) (p : ℕ→K) := p 0+x*(p 1+x*(p 2+x*(p 3+x*(p 4+x*(p 5+x*(p 6+x*(p 7+x*(p 8+x*(p 9+x*(p 10+x*(p 11)))))))))))

set_option maxHeartbeats 2000000 in
theorem collect_rows {K : Type*} [CommRing K] (x : K) (l u p v : ℕ→K) (result : K)
    (h0 : rowValue l u p v 0=result)
    (h1 : rowValue l u p v 1=0)
    (h2 : rowValue l u p v 2=0)
    (h3 : rowValue l u p v 3=0)
    (h4 : rowValue l u p v 4=0)
    (h5 : rowValue l u p v 5=0)
    (h6 : rowValue l u p v 6=0)
    (h7 : rowValue l u p v 7=0)
    (h8 : rowValue l u p v 8=0)
    (h9 : rowValue l u p v 9=0)
    (h10 : rowValue l u p v 10=0)
    (h11 : rowValue l u p v 11=0) :
    hor4 x l*hor9 x u+hor10 x p*hor3 x v=result := by
  have all : hor4 x l*hor9 x u+hor10 x p*hor3 x v=hor12 x (rowValue l u p v):=by
    change (l 0+x*(l 1+x*(l 2+x*(l 3))))*(u 0+x*(u 1+x*(u 2+x*(u 3+x*(u 4+x*(u 5+x*(u 6+x*(u 7+x*(u 8)))))))))+(p 0+x*(p 1+x*(p 2+x*(p 3+x*(p 4+x*(p 5+x*(p 6+x*(p 7+x*(p 8+x*(p 9))))))))))*(v 0+x*(v 1+x*(v 2)))=((l 0)*(u 0)+(p 0)*(v 0))+x*(((l 0)*(u 1)+((l 1)*(u 0)+((p 0)*(v 1)+(p 1)*(v 0))))+x*(((l 0)*(u 2)+((l 1)*(u 1)+((l 2)*(u 0)+((p 0)*(v 2)+((p 1)*(v 1)+(p 2)*(v 0))))))+x*(((l 0)*(u 3)+((l 1)*(u 2)+((l 2)*(u 1)+((l 3)*(u 0)+((p 1)*(v 2)+((p 2)*(v 1)+(p 3)*(v 0)))))))+x*(((l 0)*(u 4)+((l 1)*(u 3)+((l 2)*(u 2)+((l 3)*(u 1)+((p 2)*(v 2)+((p 3)*(v 1)+(p 4)*(v 0)))))))+x*(((l 0)*(u 5)+((l 1)*(u 4)+((l 2)*(u 3)+((l 3)*(u 2)+((p 3)*(v 2)+((p 4)*(v 1)+(p 5)*(v 0)))))))+x*(((l 0)*(u 6)+((l 1)*(u 5)+((l 2)*(u 4)+((l 3)*(u 3)+((p 4)*(v 2)+((p 5)*(v 1)+(p 6)*(v 0)))))))+x*(((l 0)*(u 7)+((l 1)*(u 6)+((l 2)*(u 5)+((l 3)*(u 4)+((p 5)*(v 2)+((p 6)*(v 1)+(p 7)*(v 0)))))))+x*(((l 0)*(u 8)+((l 1)*(u 7)+((l 2)*(u 6)+((l 3)*(u 5)+((p 6)*(v 2)+((p 7)*(v 1)+(p 8)*(v 0)))))))+x*(((l 1)*(u 8)+((l 2)*(u 7)+((l 3)*(u 6)+((p 7)*(v 2)+((p 8)*(v 1)+(p 9)*(v 0))))))+x*(((l 2)*(u 8)+((l 3)*(u 7)+((p 8)*(v 2)+(p 9)*(v 1))))+x*(((l 3)*(u 8)+(p 9)*(v 2)))))))))))))
    ring
  rw [all,hor12,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  simp

end RKResearch.Certified.Graded.DepthEight.LostHead
