module
public import SDIRKSevenPackedConvolution

@[expose] public section
namespace RKResearch.PackedConvolution

theorem pack_append (B : Nat) (a b : List Nat) :
    pack B (a++b)=pack B a+B^a.length*pack B b := by
  induction a with
  | nil => simp [pack]
  | cons x a ih =>
    change x+B*pack B (a++b)=x+B*pack B a+B^(a.length+1)*pack B b
    rw [ih,Nat.mul_add,Nat.add_assoc,Nat.pow_succ']
    ac_rfl

/-- Span of the first n digit slots does not see any added high block. -/
theorem digits_ignore_high (B : Nat) (hb : 0<B) (n x k : Nat) :
    digits B n (x+B^n*k)=digits B n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have e : B^(n+1)*k=B*(B^n*k) := by rw [Nat.pow_succ',Nat.mul_assoc]
    rw [e]
    simp only [digits,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hb,ih]

theorem digits_mod_pow (B : Nat) (hb : 0<B) (n x : Nat) :
    digits B n (x%B^n)=digits B n x := by
  calc
    _ = digits B n (x%B^n+B^n*(x/B^n)) := (digits_ignore_high B hb _ _ _).symm
    _ = _ := congrArg (digits B n) (Nat.mod_add_div x _)

theorem digits_append (B : Nat) (n m x : Nat) :
    digits B (n+m) x=digits B n x++digits B m (x/B^n) := by
  induction n generalizing x with
  | zero => simp [digits]
  | succ n ih =>
    have s : n+1+m=n+m+1 := by omega
    rw [s]
    simp only [digits,ih,List.cons_append,Nat.div_div_eq_div_mul,Nat.pow_succ']

/-- Divide-and-conquer positional encoding. Splitting long lists avoids
quadratic traversal of the same arbitrarily large integer prefix. -/
def packBalanced (B : Nat) : Nat→List Nat→Nat
  | 0,a => pack B a
  | f+1,a => if a.length≤16 then pack B a else
      let m:=a.length/2
      packBalanced B f (a.take m)+B^m*packBalanced B f (a.drop m)

/-- Decode two bounded halves rather than visiting the full big integer
with one division at each coefficient. -/
def digitsBalanced (B : Nat) : Nat→Nat→Nat→List Nat
  | 0,n,x => digits B n x
  | f+1,n,x => if n≤16 then digits B n x else
      let m:=n/2
      let pow:=B^m
      digitsBalanced B f m (x%pow)++digitsBalanced B f (n-m) (x/pow)

theorem packBalanced_eq (B f : Nat) (a : List Nat) : packBalanced B f a=pack B a := by
  induction f generalizing a with
  | zero => rfl
  | succ f ih =>
    unfold packBalanced
    split
    · rfl
    · change packBalanced B f (a.take (a.length/2))+
          B^(a.length/2)*packBalanced B f (a.drop (a.length/2))=_
      rw [ih,ih]
      have c : (a.take (a.length/2)).length=a.length/2 := by
        rw [List.length_take,Nat.min_eq_left (by omega)]
      have q := pack_append B (a.take (a.length/2)) (a.drop (a.length/2))
      rw [List.take_append_drop,c] at q
      exact q.symm

theorem digitsBalanced_eq (B : Nat) (hb : 0<B) (f n x : Nat) :
    digitsBalanced B f n x=digits B n x := by
  induction f generalizing n x with
  | zero => rfl
  | succ f ih =>
    unfold digitsBalanced
    split
    · rfl
    · change digitsBalanced B f (n/2) (x%B^(n/2))++
          digitsBalanced B f (n-n/2) (x/B^(n/2))=_
      rw [ih,ih,digits_mod_pow B hb]
      have e : n/2+(n-n/2)=n := by omega
      exact (digits_append B (n/2) (n-n/2) x).symm.trans (congrArg (fun k=>digits B k x) e)

def packedMod101Balanced (a b : List Nat) : List Nat :=
  (digitsBalanced carryBase 10 (a.length+b.length)
    (packBalanced carryBase 10 a*packBalanced carryBase 10 b)).map (·%101)

theorem packedMod101Balanced_eq (a b : List Nat) :
    packedMod101Balanced a b=packedMod101 a b := by
  unfold packedMod101Balanced packedMod101 packedProd
  rw [digitsBalanced_eq _ (by decide),packBalanced_eq,packBalanced_eq]

#print axioms packedMod101Balanced_eq

end RKResearch.PackedConvolution
end
