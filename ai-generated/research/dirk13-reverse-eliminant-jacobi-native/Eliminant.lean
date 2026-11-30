module

public import Init

@[expose] public section

namespace RKCert.DIRK13ReverseGate
variable {R : Type u} [Lean.Grind.CommRing R]

/-- The two actual diagonal reads, with d also fixed by the scalar nodal hull.
No entire matrix of nonpolynomial features is inverted. -/
theorem linearRead (d e k beta u q l0 m0 l m : R)
    (hd : d = e + beta*k) (h0 : d*beta = beta*l0-m0)
    (hm : d*(u*beta+q)=beta*l-m) :
    beta*(k*q-l+u*l0)=u*m0-e*q-m := by
  calc
    beta*(k*q-l+u*l0) = (d-e)*q - (d*(u*beta+q)+m) + u*(d*beta+m0) := by grind
    _ = u*m0-e*q-m := by grind

/-- Independent true reads at m=1,2 imply a cross relation even if one or both
linear slope pivots vanish. The powers x and x^2 are the actual clock reads. -/
theorem fifthCross (d e k beta x q1 q2 l0 m0 l1 m1 l2 m2 : R)
    (hd : d=e+beta*k) (h0 : d*beta=beta*l0-m0)
    (h1 : d*(x*beta+q1)=beta*l1-m1)
    (h2 : d*(x^2*beta+q2)=beta*l2-m2) :
    (x*m0-e*q1-m1)*(k*q2-l2+x^2*l0) -
      (x^2*m0-e*q2-m2)*(k*q1-l1+x*l0)=0 := by
  have a := linearRead d e k beta x q1 l0 m0 l1 m1 hd h0 h1
  have b := linearRead d e k beta (x^2) q2 l0 m0 l2 m2 hd h0 h2
  rw [← a, ← b]
  grind

/-- Scalar-versus-nonlinear read for the regular single-overlap third site or
ordinary fourth site. Kc²+D c l+M l² must vanish without dividing by l. -/
theorem quadraticEliminant (k d m beta l c : R)
    (hq : k*beta^2+d*beta+m=0) (hl : beta*l=c) :
    k*c^2+d*c*l+m*l^2=0 := by
  rw [←hl]
  calc
    _ = (k*beta^2+d*beta+m)*l^2 := by grind
    _ = 0 := by rw [hq]; grind

/-- Pure-band fifth-site ordinary and exceptional pivots, and single-overlap
fourth-site gate: an a-priori identity V=C1 U2-C2 U1=x²(x-t)²v and a
nonzero recovered coefficient cannot coexist with two paid physical reads.
A zero pivot U1/U2 has not been cancelled. -/
theorem separatedRootRejected
    (nodiv : ∀ a b : R, a*b=0 → a=0 ∨ b=0)
    (x t v beta u1 u2 c1 c2 g h : R)
    (hx : x≠0) (hxt : x-t≠0) (hh : h≠0)
    (hf : g*v=h) (ha : beta*u1=c1) (hb : beta*u2=c2)
    (hV : c1*u2-c2*u1=x^2*(x-t)^2*v) : False := by
  have hvn : v≠0 := by intro hn; rw [hn] at hf; grind
  have hz : c1*u2-c2*u1=0 := by rw [←ha,←hb]; grind
  have zw : ((x*x)*((x-t)*(x-t)))*v=0 := by grind
  rcases nodiv _ _ zw with j | j
  · rcases nodiv _ _ j with j | j
    · rcases nodiv _ _ j with j | j <;> exact hx j
    · rcases nodiv _ _ j with j | j <;> exact hxt j
  · exact hvn j

#print axioms linearRead
#print axioms fifthCross
#print axioms quadraticEliminant
#print axioms separatedRootRejected
end RKCert.DIRK13ReverseGate
