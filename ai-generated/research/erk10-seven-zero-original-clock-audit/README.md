# Independent physical-clock audit of the regular seven-zero scalar exit

This receipt is specifically for the regular final seven-zero chart after the true paired rows, grades and chronology are established. It independently checks the original physical clock p and the actual ordinary weights on seven nodes. It does not use the other parametrization's projection on w/t.

Write t=p/2 and let p,w,q be the physical clocks in the three mixed pairs 4/5, 6/7, 10/11. These are nonzero different nonterminal true scores. The other two nonzero distinct live marks are a,b; the remaining live sites are literal 0 and terminal 1. Write H=X(42X^4−84X^3+56X²−14X+1), U=X²(X−p)², V=JU, Uq=(1−X)²(X−q)². The genuine necessary gates are
```
p^5 H(w) = w^3(10p²−15pw+6w²) H(p)
M = w ∫ U Uq − ∫ (XU−V) Uq = 0.
```
In the regular chart H(p)≠0 by the genuine row-5 score. Divide the first equality only by p w(w−p) to give F(p,w)=0. Write T=X(1−X)(X−p)(X−w)(X−q) and m_j=∫X^j T. The monic quadratic (X−a)(X−b) gives a nonzero kernel vector for the 3×3 Hankel matrix [m_(i+j)], i,j=0..2, from precision nine. Its determinant K vanishes. The exact rational resultant L=Res_q(M,K) has bidegree (12,9) in (p,w), and
```
Res_w(F,L) ∝ (H(p)/p)^6 F57(p)
```
where F57 is rationally irreducible of degree 57. Thus only F57 can occur. The local standalone replay recomputes these polynomial objects over the rationals; it does not infer an exact minimal field from a modular gcd.

Use the simple root p=26 modulo 53 of F57 with its leading term preserved. After specialization F,L preserve their degrees 3,9 in w and have gcd w−10. At (p,w)=(26,10), M,K preserve respective q-degrees 2,3 with gcd q−46. Any exact solution admits a reduction at an extension of this place; the unit leading coefficients force the successive unknowns to be integral with these unique residues. The leading 2×2 Hankel pivot is a unit. Cramer's sum and product recover the monic quadratic of a,b; its distinct reductions are 9,19. All seven nodes are different, and their degree-six integrated actual cardinal masses in order 0,p,w,q,9,19,1 are (40,33,8,24,27,32,49), nonzero with all ten moments verified. All displayed unit tests and determinants are independent of any particular extension of the residue field.

For the zero-second-marked-base possibility, an unused actual live node would have to be (1+q)/2, giving nonzero quadratic residual 52. For the zero-third-marked-base possibility, the requisite expression 3(1−q)^2−4(2−a−b)(1−q)+6(1−a)(1−b) has residue 33.

If all physical 13,12,11 are genuinely live, their marks are a,b,q respectively. Let T6 be the monic hull of the six actual nonterminal regular marks 0,p,w,q,a,b. True rough ghost values lie on a cubic R; on the six regular nonterminals h_i R(c_i) is one nonzero multiple of 1/T6′(c_i). The multiple cannot be zero: q is genuinely h-active and the rough member of that pair has R(q)≠0. The three masked head power readings up to a common scale are thus W_i=(1−c_i)b_i T6′(c_i) R(c_i). For y_i=(1−c_i)/(1−q), the necessary local identities are
```
(2y_b−1) W_b =(2y_a−1) W_a
(2y_b−1) W_q =[6y_a y_b−4(y_a+y_b)+3]W_a.
```
The actual three rough readings R(t)=1,R(p)=−4,R(w)=−(w/t)^2(w/t−2) reduce to (1,49,49). Their quadratic interpolant is R0=42X²+25X+51, so at this place R=R0+γ(X−t)(X−p)(X−w) with only one free exact coefficient. Each necessary head identity is linear in γ. The two linear coefficients and two constants must give a zero compatibility determinant, regardless of whether γ is integral or one of the slopes is zero. The determinant, with one fixed orientation, has values 4 and 46 in the two orders of a,b. Thus the actual regular branch is impossible for every conjugate of the exact degree-57 fibre.

Run python3 replay.py with SymPy. The independent pre-replacement computation and pinned audit found the same three exclusions. This reconstructed artifact concerns the scalar exit, not a substitute for the written proof of which physical rows enter it.
