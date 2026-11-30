module

public import Init

@[expose] public section
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace RKCert.DIRK13RankOne

variable {R : Type u} [Lean.Grind.CommRing R]
variable {I : Type v}
abbrev Vec (R : Type u) (s : Nat) := Fin s → R
abbrev Mat (R : Type u) (s : Nat) := Fin s → Fin s → R

def sum (L : List I) (f : I → R) : R :=
  match L with
  | [] => 0
  | x::xs => f x+sum xs f

theorem sum_zero_on (L : List I) (f : I → R) (h : ∀ i∈L, f i=0) :
    sum L f=0 := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have h0:=h x (by simp)
    have h1:=ih (fun i hi => h i (by simp [hi]))
    simp only [sum,h0,h1]; grind

theorem sum_split (L : List I) (f g : I → R) (a : R) :
    sum L (fun i=>f i+a*g i)=sum L f+a*sum L g := by
  induction L with
  | nil => simp only [sum]; grind
  | cons i L ih => simp only [sum,ih]; grind

theorem sum_single [DecidableEq I] (L : List I) (s : I) (a : R)
    (hn : L.Nodup) (hm : s∈L) :
    sum L (fun i=>if i=s then a else 0)=a := by
  induction L with
  | nil => simp at hm
  | cons i L ih =>
    obtain ⟨h0,h1⟩:=List.nodup_cons.mp hn
    by_cases he:i=s
    · subst i
      have zero:=sum_zero_on L (fun i=>if i=s then a else 0)
        (fun i hi => by have ne:i≠s:=by intro e; subst i; exact h0 hi
                        simp [ne])
      simp only [sum,if_pos rfl,zero]; grind
    · have hmem:s∈L := (List.mem_cons.mp hm).resolve_left (fun g=>he g.symm)
      simp only [sum,if_neg he,ih h1 hmem]; grind

variable {s : Nat}
def dot (u v : Vec R s) : R := sum (List.finRange s) (fun i=>u i*v i)
def mv (A : Mat R s) (v : Vec R s) : Vec R s := fun i=>dot (A i) v
def tmv (A : Mat R s) (v : Vec R s) : Vec R s := fun j=>dot (fun i=>A i j) v
def upd (A : Mat R s) (w d : Vec R s) : Mat R s := fun i j=>A i j+w i*d j
def Lower (A : Mat R s) := ∀ i j, i.val<j.val → A i j=0
def spike (i : Fin s) (a : R) : Vec R s := fun j=>if j=i then a else 0
def oneVec : Vec R s := fun _=>1

theorem dot_spike (b : Vec R s) (i : Fin s) (a : R) :
    dot b (spike i a)=b i*a := by
  unfold dot spike
  have eq : (fun j=>b j*(if j=i then a else 0)) = (fun j=>if j=i then b i*a else 0) := by
    funext j; by_cases h:j=i
    · subst j; simp
    · simp only [if_neg h]; grind
  rw [eq]
  exact sum_single _ _ _ (List.nodup_finRange _) (List.mem_finRange _)

theorem dot_shift (v x w : Vec R s) (a : R) :
    dot v (fun i=>x i+w i*a)=dot v x+dot v w*a := by
  have eq : (fun i=>v i*(x i+w i*a))=(fun i=>v i*x i+a*(v i*w i)) := by
    funext i; grind
  unfold dot; rw [eq,sum_split]; grind

theorem mv_upd_at (A : Mat R s) (w d z : Vec R s) (i : Fin s) :
    mv (upd A w d) z i=mv A z i+w i*dot d z := by
  have eq : (fun j=>(A i j+w i*d j)*z j)=(fun j=>A i j*z j+w i*(d j*z j)) := by
    funext j; grind
  unfold mv dot upd; rw [eq,sum_split]

theorem tmv_upd_at (A : Mat R s) (w d z : Vec R s) (j : Fin s) :
    tmv (upd A w d) z j=tmv A z j+dot z w*d j := by
  have eq : (fun i=>(A i j+w i*d j)*z i)=(fun i=>A i j*z i+d j*(z i*w i)) := by
    funext i; grind
  unfold tmv dot upd; rw [eq,sum_split]; grind

theorem lower_upd (A : Mat R s) (w d : Vec R s) (r : Fin s)
    (hA : Lower A) (hw : ∀ i, i.val<r.val → w i=0)
    (hd : ∀ j, r.val<j.val → d j=0) : Lower (upd A w d) := by
  intro i j e; have h0:=hA i j e
  by_cases h:i.val<r.val
  · have h1:=hw i h; simp only [upd,h0,h1]; grind
  · have h1:=hd j (by omega); simp only [upd,h0,h1]; grind

/-- Exact ordered binary presentation used by RKCert.Tree: attach prepends
the first child, rather than adding a new root at every binary node. -/
inductive Tree where
  | leaf : Tree
  | attach (c r : Tree) : Tree

def order : Tree → Nat
  | .leaf => 1
  | .attach c r => order c+order r

theorem order_pos (t : Tree) : 0<order t := by
  induction t with
  | leaf => decide
  | attach c r hc hr => simp only [order]; omega

def stage (A : Mat R s) : Tree → Vec R s
  | .leaf => oneVec
  | .attach c r => fun i=>mv A (stage A c) i*stage A r i

def weight (A : Mat R s) (b : Vec R s) (t : Tree) : R := dot b (stage A t)

def kills (d : Vec R s) (A : Mat R s) (m : Nat) : Prop :=
  ∀ t, order t≤m → dot d (stage A t)=0

/-- The numerical internal stages for every physical tree, not just chains
or tall trees, agree through one full order above the annihilator budget. -/
theorem stages_preserved (A : Mat R s) (w d : Vec R s) (m : Nat)
    (hd : kills d A m) (t : Tree) (h : order t≤m+1) :
    stage (upd A w d) t=stage A t := by
  induction t with
  | leaf => rfl
  | attach c r hc hr =>
    have pc:=order_pos c
    have pr:=order_pos r
    simp only [order] at h
    have ec:=hc (by omega)
    have er:=hr (by omega)
    have dc:=hd c (by omega)
    funext i
    simp only [stage,ec,er,mv_upd_at,dc]; grind

/-- The next size gains one only on a unary root. Its correction is in
the actual vector direction w, and vanishes on taking its output. -/
theorem weights_preserved (A : Mat R s) (b w d : Vec R s) (m : Nat)
    (hd : kills d A m) (bw : dot b w=0) (t : Tree) (h : order t≤m+2) :
    weight (upd A w d) b t=weight A b t := by
  cases t with
  | leaf => rfl
  | attach c r =>
    have pc:=order_pos c
    have pr:=order_pos r
    simp only [order] at h
    have ec:=stages_preserved A w d m hd c (by omega)
    have er:=stages_preserved A w d m hd r (by omega)
    by_cases small:order c≤m
    · have dc:=hd c small
      unfold weight; apply congrArg (dot b); funext i
      simp only [stage,ec,er,mv_upd_at,dc]; grind
    · cases r with
      | attach r₁ r₂ =>
        have p1:=order_pos r₁
        have p2:=order_pos r₂
        simp only [order] at h
        omega
      | leaf =>
        have e : stage (upd A w d) (.attach c .leaf) =
            fun i=>mv A (stage A c) i+w i*dot d (stage A c) := by
          funext i; simp only [stage,ec,oneVec,mv_upd_at]; grind
        have e0 : stage A (.attach c .leaf)=mv A (stage A c) := by
          funext i; simp only [stage,oneVec]; grind
        unfold weight; rw [e,e0,dot_shift,bw]; grind

def disc (A : Mat R s) (b q : Vec R s) : Vec R s := fun j=>tmv A b j-q j

/-- Full signed first surgery with a displayed multiplicative inverse.
All sizes through 13 keep their original *stage vectors* when m=12. -/
theorem normalize_first {n : Nat} (A : Mat R (n+1)) (b q : Vec R (n+1))
    (inv : R) (hbi : b (Fin.last n)*inv=1) (hA : Lower A) (m : Nat)
    (hd : kills (disc A b q) A m) :
    let w := spike (Fin.last n) (-inv)
    let A' := upd A w (disc A b q)
    Lower A' ∧ tmv A' b=q ∧
    ∀ t, order t≤m+1 → stage A' t=stage A t := by
  dsimp only
  refine ⟨lower_upd A _ _ (Fin.last n) hA ?_ ?_,?_,?_⟩
  · intro i h; have ne:i≠Fin.last n:=by intro e; subst i; omega
    simp [spike,ne]
  · intro j h; have := Fin.le_last j; omega
  · funext j
    rw [tmv_upd_at,dot_spike]
    simp only [disc]; grind
  · exact fun t ht=>stages_preserved _ _ _ m hd t ht

section Fubini
variable {J : Type w}

theorem sum_add_map (L : List I) (f g : I → R) :
    sum L (fun i=>f i+g i)=sum L f+sum L g := by
  induction L with
  | nil => simp only [sum]; grind
  | cons i L ih => simp only [sum,ih]; grind

theorem sum_mul_map (L : List I) (f : I → R) (a : R) :
    sum L (fun i=>a*f i)=a*sum L f := by
  induction L with
  | nil => simp only [sum]; grind
  | cons i L ih => simp only [sum,ih]; grind

theorem sum_swap (L : List I) (M : List J) (f : I → J → R) :
    sum L (fun i=>sum M (fun j=>f i j))=sum M (fun j=>sum L (fun i=>f i j)) := by
  induction L with
  | nil => simp only [sum]; exact (sum_zero_on M _ (fun _ _=>rfl)).symm
  | cons i L ih => simp only [sum,ih,sum_add_map]

theorem flip (A : Mat R s) (b z : Vec R s) :
    dot (tmv A b) z=dot b (mv A z) := by
  let L:=List.finRange s
  change sum L (fun j=>sum L (fun i=>A i j*b i)*z j)=
    sum L (fun i=>b i*sum L (fun j=>A i j*z j))
  calc
    _=sum L (fun j=>sum L (fun i=>z j*(A i j*b i))) := by
      apply congrArg (sum L); funext j; rw [sum_mul_map]; grind
    _=sum L (fun i=>sum L (fun j=>z j*(A i j*b i))) := sum_swap _ _ _
    _=sum L (fun i=>sum L (fun j=>b i*(A i j*z j))) := by
      apply congrArg (sum L); funext i; apply congrArg (sum L); funext j; grind
    _=_ := by apply congrArg (sum L); funext i; rw [sum_mul_map]
end Fubini

def clock (A : Mat R s) : Vec R s := mv A oneVec
def mir (A : Mat R s) : Vec R s := fun i=>1-clock A i
def by1 (A : Mat R s) (b : Vec R s) : Vec R s := fun i=>b i*mir A i
def by2 (A : Mat R s) (b : Vec R s) (half : R) : Vec R s :=
  fun i=>half*b i*mir A i*mir A i
def D1 (A : Mat R s) (b : Vec R s) : Vec R s := disc A b (by1 A b)
def D2 (A : Mat R s) (b : Vec R s) (half : R) : Vec R s :=
  disc A (by1 A b) (by2 A b half)

theorem dot_diff (f g z : Vec R s) :
    dot (fun i=>f i-g i) z=dot f z-dot g z := by
  unfold dot; induction List.finRange s with
  | nil => simp only [sum]; grind
  | cons i L ih => simp only [sum,ih]; grind

theorem dot_by1 (A : Mat R s) (b z : Vec R s) :
    dot (by1 A b) z=dot b z-dot b (fun i=>clock A i*z i) := by
  unfold dot by1 mir; induction List.finRange s with
  | nil => simp only [sum]; grind
  | cons i L ih => simp only [sum,ih]; grind

theorem dot_by2 (A : Mat R s) (b z : Vec R s) (half : R) :
    dot (by2 A b half) z=half*(dot b z-2*dot b (fun i=>clock A i*z i)+
        dot b (fun i=>clock A i*(clock A i*z i))) := by
  unfold dot by2 mir; induction List.finRange s with
  | nil => simp only [sum]; grind
  | cons i L ih => simp only [sum,ih]; grind

def unary (t : Tree) : Tree := .attach t .leaf
def addLeaf (t : Tree) : Tree := .attach .leaf t

theorem stage_unary (A : Mat R s) (t : Tree) :
    stage A (unary t)=mv A (stage A t) := by
  funext i; simp only [unary,stage,oneVec]; grind

theorem stage_addLeaf (A : Mat R s) (t : Tree) :
    stage A (addLeaf t)=fun i=>clock A i*stage A t i := rfl

theorem D1_tree (A : Mat R s) (b : Vec R s) (t : Tree) :
    dot (D1 A b) (stage A t)=
      weight A b (unary t)-weight A b t+weight A b (addLeaf t) := by
  unfold D1 disc
  rw [dot_diff,flip,dot_by1]
  unfold weight
  rw [stage_unary,stage_addLeaf]; grind

theorem D2_tree (A : Mat R s) (b : Vec R s) (half : R) (t : Tree) :
    dot (D2 A b half) (stage A t)=
      weight A b (unary t)-weight A b (addLeaf (unary t))-
        half*(weight A b t-2*weight A b (addLeaf t)+weight A b (addLeaf (addLeaf t))) := by
  unfold D2 disc; rw [dot_diff,flip,dot_by1,dot_by2]
  unfold weight; simp only [stage_addLeaf,stage_unary]

/-- Size and child density in the ground ring (recursion commutes with
the ordinary natural-number density and its canonical scalar cast). -/
def sz {R : Type u} [Lean.Grind.CommRing R] : Tree → R
  | .leaf => 1
  | .attach c r => sz c+sz r
def child {R : Type u} [Lean.Grind.CommRing R] : Tree → R
  | .leaf => 1
  | .attach c r => sz c*child c*child r
def density (R : Type u) [Lean.Grind.CommRing R] (t : Tree) : R := sz t*child t
def HasOrder (A : Mat R s) (b : Vec R s) (p : Nat) :=
  ∀ t, order t≤p → density R t*weight A b t=1

private theorem D1_scalar (n mu T U L : R)
    (hT : n*mu*T=1) (hU : (n+1)*n*mu*U=1)
    (hL : (n+1)*mu*L=1) : U-T+L=0 := by
  let a:=(n+1)*n*mu
  have h : a*(U-T+L)=0 := calc
    _=(n+1)*n*mu*U-(n+1)*(n*mu*T)+n*((n+1)*mu*L) := by dsimp [a]; grind
    _=0 := by rw [hU,hT,hL]; grind
  calc
    _=((n+1)*n*mu*U)*(U-T+L) := by rw [hU]; grind
    _=U*(a*(U-T+L)) := by dsimp [a]; grind
    _=0 := by rw [h]; grind

private theorem D2_scalar (n mu T U L UL LL half : R) (hf : 2*half=1)
    (hT : n*mu*T=1) (hU : (n+1)*n*mu*U=1) (hL : (n+1)*mu*L=1)
    (hUL : (n+2)*n*mu*UL=1) (hLL : (n+2)*mu*LL=1) :
    U-UL-half*(T-2*L+LL)=0 := by
  let a:=(n+2)*(n+1)*n*mu
  let x:=U-UL-half*(T-2*L+LL)
  have h : a*x=0 := calc
    _=(n+2)*((n+1)*n*mu*U)-(n+1)*((n+2)*n*mu*UL)-
        half*((n+2)*(n+1)*(n*mu*T)-2*(n+2)*n*((n+1)*mu*L)+n*(n+1)*((n+2)*mu*LL)) := by
      dsimp [a,x]; grind
    _=0 := by rw [hU,hUL,hT,hL,hLL]; grind
  change x=0
  calc
    _=(((n+1)*n*mu*U)*((n+2)*mu*LL))*x := by rw [hU,hLL]; grind
    _=(U*mu*LL)*(a*x) := by dsimp [a]; grind
    _=0 := by rw [h]; grind

theorem true_D1_kills (A : Mat R s) (b : Vec R s) (m : Nat)
    (ho : HasOrder A b (m+1)) : kills (D1 A b) A m := by
  intro t ht
  rw [D1_tree]
  have e0:=ho t (by omega)
  have e1:=ho (unary t) (by simp only [unary,order]; omega)
  have e2:=ho (addLeaf t) (by simp only [addLeaf,order]; omega)
  simp only [density,unary,addLeaf,sz,child] at e0 e1 e2
  apply D1_scalar (sz t) (child t) <;> try simp only [unary,addLeaf]
  all_goals grind

theorem true_D2_kills (A : Mat R s) (b : Vec R s) (m : Nat) (half : R)
    (hf : 2*half=1) (ho : HasOrder A b (m+2)) : kills (D2 A b half) A m := by
  intro t ht; rw [D2_tree]
  have e0:=ho t (by omega)
  have e1:=ho (unary t) (by simp only [unary,order]; omega)
  have e2:=ho (addLeaf t) (by simp only [addLeaf,order]; omega)
  have e3:=ho (addLeaf (unary t)) (by simp only [addLeaf,unary,order]; omega)
  have e4:=ho (addLeaf (addLeaf t)) (by simp only [addLeaf,order]; omega)
  simp only [density,unary,addLeaf,sz,child] at e0 e1 e2 e3 e4
  apply D2_scalar (sz t) (child t) <;> try simp only [unary,addLeaf]
  all_goals grind

def childNat : Tree → Nat
  | .leaf => 1
  | .attach c r => order c*childNat c*childNat r

def rNat {R : Type u} [Lean.Grind.CommRing R] : Nat → R
  | 0 => 0
  | n+1 => rNat n+1

private theorem rNat_add (m n : Nat) :
    rNat (R:=R) (m+n)=rNat m+rNat n := by
  induction n with
  | zero => simp only [Nat.add_zero,rNat]; grind
  | succ n ih => simp only [Nat.add_succ,rNat,ih]; grind
private theorem rNat_mul (m n : Nat) :
    rNat (R:=R) (m*n)=rNat m*rNat n := by
  induction n with
  | zero => simp only [Nat.mul_zero,rNat]; grind
  | succ n ih => rw [Nat.mul_succ,rNat_add,ih]; simp only [rNat]; grind

theorem sz_nat (t : Tree) : sz (R:=R) t=rNat (order t) := by
  induction t with
  | leaf => simp only [sz,order,rNat]; grind
  | attach c r hc hr => simp only [sz,order,hc,hr,rNat_add]

theorem child_nat (t : Tree) : child (R:=R) t=rNat (childNat t) := by
  induction t with
  | leaf => simp only [child,childNat,rNat]; grind
  | attach c r hc hr => simp only [child,childNat,hc,hr,sz_nat,rNat_mul]

theorem density_nat (t : Tree) : density R t=rNat (order t*childNat t) := by
  simp only [density,sz_nat,child_nat,rNat_mul]

theorem clock_upd (A : Mat R s) (w d : Vec R s) (hd : dot d oneVec=0) :
    clock (upd A w d)=clock A := by
  funext i; simp only [clock,mv_upd_at,hd]; grind

theorem by1_eq {A B : Mat R s} (b : Vec R s) (hc : clock A=clock B) :
    by1 A b=by1 B b := by funext i; simp only [by1,mir,hc]
theorem by2_eq {A B : Mat R s} (b : Vec R s) (hf : R) (hc : clock A=clock B) :
    by2 A b hf=by2 B b hf := by funext i; simp only [by2,mir,hc]

/-- Original b and c unchanged, all rooted stages through size 13 unchanged,
and an actual vanishing D1. No sign on b or on any of its entries. -/
theorem first13 {n : Nat} (A : Mat R (n+1)) (b : Vec R (n+1))
    (inv : R) (hbi : b (Fin.last n)*inv=1) (hA : Lower A)
    (ho : HasOrder A b 13) :
    ∃ B : Mat R (n+1), Lower B ∧ HasOrder B b 13 ∧ clock B=clock A ∧
      tmv B b=by1 B b ∧ ∀ t, order t≤13 → stage B t=stage A t := by
  let d:=D1 A b
  let w:=spike (Fin.last n) (-inv)
  let B:=upd A w d
  have hd : kills d A 12:=true_D1_kills A b 12 ho
  obtain ⟨ht,hn,hs⟩:=normalize_first A b (by1 A b) inv hbi hA 12 hd
  change ∀ t, order t≤13 → stage B t=stage A t at hs
  have hc:clock B=clock A:=clock_upd A w d (hd .leaf (by decide))
  refine ⟨B,ht,?_,hc,?_,hs⟩
  · intro t h
    have hx:=ho t h
    unfold weight at hx ⊢; rw [hs t h]; exact hx
  · rw [by1_eq b hc]; exact hn

theorem tail_tmv (A : Mat R s) (z : Vec R s) (r : Fin s) (hA : Lower A)
    (hz : ∀ i, r.val<i.val → z i=0) (j : Fin s) (hj : r.val<j.val) :
    tmv A z j=0 := by
  apply sum_zero_on; intro i _
  change A i j*z i=0
  by_cases h:i.val<j.val
  · rw [hA i j h]; grind
  · rw [hz i (by omega)]; grind

theorem D2_tail (A : Mat R s) (b : Vec R s) (half : R) (r : Fin s)
    (hA : Lower A) (h : ∀ i, r.val<i.val → by1 A b i=0)
    (j : Fin s) (hj : r.val<j.val) : D2 A b half j=0 := by
  have hz:=h j hj
  have he:=tail_tmv A _ r hA h j hj
  simp only [D2,disc,he,by2]; unfold by1 at hz; grind

theorem dot_sumR (b f g : Vec R s) :
    dot b (fun i=>f i+g i)=dot b f+dot b g := by
  unfold dot; induction List.finRange s with
  | nil => simp only [sum]; grind
  | cons i L ih => simp only [sum,ih]; grind

/-- Literal two-row normalizer at the last nonzero reflected weighted clock
r and the terminal k. This ring-level theorem asks for the two actual units. -/
theorem second13_units {n : Nat} (A : Mat R (n+1)) (b : Vec R (n+1))
    (r : Fin (n+1)) (half binv rinv : R)
    (hh : 2*half=1) (hb : b (Fin.last n)*binv=1) (hu : by1 A b r*rinv=1)
    (hr : ∀ i, r.val<i.val → by1 A b i=0)
    (hA : Lower A) (ho : HasOrder A b 13)
    (h1 : tmv A b=by1 A b) (end0 : mir A (Fin.last n)=0) :
    ∃ B : Mat R (n+1), Lower B ∧ HasOrder B b 13 ∧ clock B=clock A ∧
      tmv B b=by1 B b ∧ tmv B (by1 B b)=by2 B b half ∧
      ∀ t, order t≤12 → stage B t=stage A t := by
  let k:=Fin.last n
  let w:Vec R (n+1):=fun i=>spike r (-rinv) i+spike k (binv*b r*rinv) i
  let d:=D2 A b half
  let B:=upd A w d
  have hd : kills d A 11:=true_D2_kills A b 11 half hh ho
  have hs : ∀ t, order t≤12 → stage B t=stage A t:=
    fun t h=>stages_preserved A w d 11 hd t h
  have hc : clock B=clock A:=clock_upd A w d (hd .leaf (by decide))
  have bw:dot b w=0 := by
    dsimp only [w]; rw [dot_sumR,dot_spike,dot_spike]
    change b r*(-rinv)+b (Fin.last n)*(binv*b r*rinv)=0; grind
  have ew:by1 A b k=0 := by simp only [k,by1,end0]; grind
  have yw:dot (by1 A b) w=(-1) := by
    dsimp only [w]; rw [dot_sumR,dot_spike,dot_spike,ew]; grind
  have htri:Lower B := by
    apply lower_upd A w d r hA
    · intro i hi
      have ne:i≠r:=by intro e; subst i; omega
      have nk:i≠k:=by intro e; subst i; dsimp [k] at hi; have:=Fin.le_last r; omega
      simp only [w,spike,if_neg ne,if_neg nk]; grind
    · exact D2_tail A b half r hA hr
  refine ⟨B,htri,?_,hc,?_,?_,hs⟩
  · intro t h
    rw [weights_preserved A b w d 11 hd bw t h]; exact ho t h
  · rw [by1_eq b hc,←h1]; funext j; simp only [B,tmv_upd_at,bw]; grind
  · rw [by1_eq b hc,by2_eq b half hc]; funext j
    simp only [B,tmv_upd_at,yw,d,D2,disc]; grind

/-- A finite physical index attains the largest active position, even with
skipped/repeated numerical clocks and signed cancellations. -/
theorem last_active (L : List (Fin s)) (f : Vec R s) (hex : ∃ i∈L, f i≠0) :
    ∃ r∈L, f r≠0 ∧ ∀ j∈L, r.val<j.val → f j=0 := by
  induction L with
  | nil => simp at hex
  | cons i L ih =>
    by_cases hrest : ∃ j∈L, f j≠0
    · obtain ⟨r,hr,hf,hm⟩:=ih hrest
      by_cases high:r.val<i.val ∧ f i≠0
      · obtain ⟨he,hn⟩:=high
        refine ⟨i,by simp,hn,?_⟩
        intro j hj e
        rcases List.mem_cons.mp hj with h|h
        · subst j; omega
        · exact hm j h (by omega)
      · refine ⟨r,by simp [hr],hf,?_⟩
        intro j hj e
        rcases List.mem_cons.mp hj with h|h
        · subst j; apply Classical.byContradiction; intro hn; exact high ⟨e,hn⟩
        · exact hm j h e
    · obtain ⟨j,hj,hn⟩:=hex
      rcases List.mem_cons.mp hj with eq|hj
      · subst j
        refine ⟨i,by simp,hn,?_⟩
        intro j hj e
        rcases List.mem_cons.mp hj with eq|hj
        · subst j; omega
        · apply Classical.byContradiction; intro hn; exact hrest ⟨j,hj,hn⟩
      · exact False.elim (hrest ⟨j,hj,hn⟩)

theorem first_mirror_moment (A : Mat R s) (b : Vec R s) (half : R)
    (hf : 2*half=1) (ho : HasOrder A b 13) :
    dot (by1 A b) oneVec=half := by
  have h0:=ho .leaf (by decide)
  have h2:=ho (addLeaf .leaf) (by decide)
  change (1:R)*1*dot b oneVec=1 at h0
  simp only [density,addLeaf,sz,child,weight,stage] at h2
  rw [dot_by1]
  change dot b oneVec-dot b (fun i=>mv A oneVec i*oneVec i)=half
  let V:=dot b (fun i=>mv A oneVec i*oneVec i)
  have hV:2*V=1:=by dsimp [V]; grind
  have e:V=half:=calc
    _=(2*half)*V := by rw [hf]; grind
    _=half*(2*V) := by grind
    _=half := by rw [hV]; grind
  change dot b oneVec-V=half
  rw [e]; grind

/- Field specialization: select the signed pivot rather than requiring
that the caller already know it; characteristic zero supplies the half. -/
theorem second13 {K : Type u} [Lean.Grind.Field K] {n : Nat}
    (A : Mat K (n+1)) (b : Vec K (n+1)) (half : K) (hh : 2*half=1)
    (hb : b (Fin.last n)≠0) (hA : Lower A) (ho : HasOrder A b 13)
    (h1 : tmv A b=by1 A b) (end0 : mir A (Fin.last n)=0) :
    ∃ B : Mat K (n+1), Lower B ∧ HasOrder B b 13 ∧ clock B=clock A ∧
      tmv B b=by1 B b ∧ tmv B (by1 B b)=by2 B b half ∧
      ∀ t, order t≤12 → stage B t=stage A t := by
  have moment:=first_mirror_moment A b half hh ho
  have hex: ∃ i∈List.finRange (n+1), by1 A b i≠0 := by
    apply Classical.byContradiction; intro hn
    have hz : dot (by1 A b) oneVec=0 := by
      apply sum_zero_on; intro j hj
      have he:by1 A b j=0 := by apply Classical.byContradiction; intro e; exact hn ⟨j,hj,e⟩
      rw [he]; grind
    have hn0 : (0:K)≠1:=Lean.Grind.Field.zero_ne_one
    grind
  obtain ⟨r,_,hu,ht⟩:=last_active _ (by1 A b) hex
  exact second13_units A b r half (b (Fin.last n))⁻¹ (by1 A b r)⁻¹ hh
    (Lean.Grind.Field.mul_inv_cancel hb) (Lean.Grind.Field.mul_inv_cancel hu)
    (fun j h=>ht j (List.mem_finRange j) h) hA ho h1 end0

/-- The lower-triangular last column has one physical contribution. -/
theorem last_tmv {n : Nat} (A : Mat R (n+1)) (z : Vec R (n+1)) (hA : Lower A) :
    tmv A z (Fin.last n)=A (Fin.last n) (Fin.last n)*z (Fin.last n) := by
  let k:=Fin.last n
  change sum _ (fun i=>A i k*z i)=A k k*z k
  have eq : (fun i=>A i k*z i)=(fun i=>if i=k then A k k*z k else 0) := by
    funext i; by_cases h:i=k
    · subst i; simp
    · have hi:i.val<k.val:=by
        have le:=Fin.le_last i
        have ne:i.val≠k.val:=fun e=>h (Fin.ext e)
        dsimp [k] at *; omega
      rw [hA i k hi]; simp only [if_neg h]; grind
  rw [eq]; exact sum_single _ _ _ (List.nodup_finRange _) (List.mem_finRange _)

theorem last_head {n : Nat} (A : Mat R (n+1)) (b : Vec R (n+1)) (half binv : R)
    (hf : 2*half=1) (hb : b (Fin.last n)*binv=1) (hA : Lower A)
    (h1 : tmv A b=by1 A b) :
    let k:=Fin.last n
    A k k=mir A k ∧ D2 A b half k=half*b k*mir A k*mir A k := by
  let k:=Fin.last n
  have eq:=congrFun h1 k
  change tmv A b (Fin.last n)=by1 A b k at eq
  rw [last_tmv A b hA] at eq
  change A k k*b k=b k*mir A k at eq
  change b k*binv=1 at hb
  have e:A k k=mir A k := calc
    _=A k k*(b k*binv) := by rw [hb]; grind
    _=(A k k*b k)*binv := by grind
    _=(b k*mir A k)*binv := by rw [eq]
    _=(b k*binv)*mir A k := by grind
    _=_ := by rw [hb]; grind
  refine ⟨e,?_⟩
  change tmv A (by1 A b) (Fin.last n)-by2 A b half k=_
  rw [last_tmv A (by1 A b) hA]
  change A k k*(b k*mir A k)-half*b k*mir A k*mir A k=_
  rw [e]
  calc
    _=((1:R)-half)*b k*mir A k*mir A k := by grind
    _=_ := by have h:1-half=half:=by grind
              rw [h]

/-- Genuine C(2) is preserved as well: both c and Ac are sizes ≤3. -/
theorem ac_eq_of_stages {A B : Mat R s}
    (hs : ∀ t, order t≤12 → stage B t=stage A t) :
    clock B=clock A ∧ mv B (clock B)=mv A (clock A) := by
  have h1:=hs (unary .leaf) (by decide)
  have h2:=hs (unary (unary .leaf)) (by decide)
  simp only [stage_unary,stage] at h1 h2
  exact ⟨h1,h2⟩

/-- The fully rooted normalization-to-chronology bridge. Supply separately
the essential-adjoint theorem forbidding a representative with both adjoints
zero. The new last component is physical, not the value at a surrogate
spectral site; the claim permits arbitrary signed and zero earlier weights. -/
theorem normalized_surviving_terminal {K : Type u} [Lean.Grind.Field K] {n : Nat}
    (A : Mat K (n+1)) (b : Vec K (n+1)) (half : K) (hh : 2*half=1)
    (hb : b (Fin.last n)≠0) (hA : Lower A) (ho : HasOrder A b 13)
    (noJoint : ∀ B : Mat K (n+1), Lower B → HasOrder B b 13 →
      tmv B b=by1 B b → tmv B (by1 B b)=by2 B b half → False) :
    ∃ B : Mat K (n+1), Lower B ∧ HasOrder B b 13 ∧ clock B=clock A ∧
      tmv B b=by1 B b ∧ mir B (Fin.last n)≠0 ∧
      B (Fin.last n) (Fin.last n)=mir B (Fin.last n) ∧
      D2 B b half (Fin.last n)=half*b (Fin.last n)*mir B (Fin.last n)*mir B (Fin.last n) ∧
      D2 B b half (Fin.last n)≠0 ∧
      ∀ t, order t≤13 → stage B t=stage A t := by
  let k:=Fin.last n
  have hbi:=Lean.Grind.Field.mul_inv_cancel hb
  obtain ⟨B,hl,hp,hc,h1,hs⟩:=first13 A b (b k)⁻¹ hbi hA ho
  have yn:mir B k≠0:=by
    intro hz
    obtain ⟨D,ld,od,_,ad1,ad2,_⟩:=second13 B b half hh hb hl hp h1 hz
    exact noJoint D ld od ad1 ad2
  obtain ⟨ed,eh⟩:=last_head B b half (b k)⁻¹ hh hbi hl h1
  refine ⟨B,hl,hp,hc,h1,yn,ed,eh,?_,hs⟩
  intro hz
  change D2 B b half k=0 at hz
  change D2 B b half k=half*b k*mir B k*mir B k at eh
  have hy:=Lean.Grind.Field.mul_inv_cancel yn
  have nz:(0:K)≠1:=Lean.Grind.Field.zero_ne_one
  change b k*(b k)⁻¹=1 at hbi
  have impossible:(0:K)=1 := calc
    _=(D2 B b half k)*(2*(b k)⁻¹*(mir B k)⁻¹*(mir B k)⁻¹) := by rw [hz]; grind
    _=(2*half)*(b k*(b k)⁻¹)*(mir B k*(mir B k)⁻¹)*(mir B k*(mir B k)⁻¹) := by
      rw [eh]; grind
    _=1 := by rw [hh,hbi,hy]; grind
  exact nz impossible

#print axioms true_D1_kills
#print axioms true_D2_kills
#print axioms stages_preserved
#print axioms weights_preserved
#print axioms first13
#print axioms second13
#print axioms normalized_surviving_terminal
end RKCert.DIRK13RankOne
