# Small-order common-diagonal classification over rings

Written algebraic proofs and exact-arithmetic evidence, not yet Lean certificates. This consolidates the strongest results from December 8–9, 2026. Here the ring is nonzero, commutative and unital. The order conditions are the denominator-cleared rooted-tree equations.

### Sharp universal five-stage order-four bound at every prescribed common diagonal over arbitrary admissible rings

The universal prescribed-diagonal order-four upper bound is **five**, and this is sharp: over both Q[g] and F_5[g] with prescribed common diagonal gamma=g, no four-stage order-four method exists. Thus the field/local-ring exact 3/4 criterion does not extend to general rings. Ordinary real minima remain unchanged.

**Universal construction.** Let R be any nonzero commutative unital ring with 24 invertible, and gamma in R. Put t=gamma−1/2, h=t²−1/12, u=−1/3. Choose actual clocks and weights
c=(gamma,gamma−1/3,1/3,1/2,2/3),
b=(0,0,3/2,−2,3/2).
This quadrature integrates polynomials through degree 3. Write x=c−gamma*1. Prescribe F=Ac=gamma²*1+2gamma*x+d, with
d=(0,0,t²+t/3,h,2h−(t²+t/3)).
The two d-moments b^T d=h and b^T(x*d)=E=1/8−5gamma/6+3gamma²/2−gamma³ follow directly. In centered clocks c−1/2, the latter condition is b^T[(c−1/2)*d]=−t/6−1/24; indeed the endpoints give (d5−d3)/4=(h−d3)/2=−t/6−1/24. They imply b^T Ac=1/6, b^T CAc=1/8.

Set all diagonals gamma. For rows 2,3,4 take a21=u, a32=d3/u, a31=x3−a32, a42=d4/u, a41=x4−a42, a43=0, with other earlier entries zero. They realize the desired clocks and F. In row 5 solve for a51 through a54 using the four coefficient rows 1,c,c²,F restricted to stages 1–4, and right sides
- x5;
- F5−gamma c5;
- (1/12−sum_(i<5)b_i(Ac²)_i)/b5−gamma c5²;
- (1/24−sum_(i<5)b_i(AF)_i)/b5−gamma F5.

The determinant is constant. Subtract the affine baseline from F and expand in its row; the determinant equals
u*[d4(t+1/6)(t−1/6)−d3*t(t−1/3)].
The expression in brackets is
(t²−1/12)(t²−1/36)−(t²+t/3)t(t−1/3)=1/432.
Thus det=−1/1296, a unit. The construction works via adjugate in Z[1/24][gamma], no extra denominators, and attains every order-four condition.

The exactness witness is the unit defect below.

**Sharpness and general four-stage necessary identity (no unit restrictions).** Let any four-stage common-diagonal tableau satisfy all order-four conditions over an admissible ring. Use shifted clocks (0,u,v,w), d3=a32*u, d4=a42*u+a43*v, and moments m1,m2,m3,h,E,J,L from the preceding notes (J=P/24, L=h m1). From the conditions and row formulas,
T=w h−E=b3 d3(w−v),
J=b4 a43 d3,
L=u h+b4 a43 v(v−u).
The four quadratures imply
N=m3−(u+w)m2+uw m1=b3 v(v−u)(v−w)
by applying them to x(x−u)(x−w). Multiply the L identity by T and use J,N to get L T−u h T+J N=0 without dividing by anything. Polynomial expansion gives
144(L T−u h T+J N)=(w−(1−2gamma))*(2gamma(1−3gamma)−(12gamma²−6gamma+1)u).
This factors the clock restriction into two charts over integral domains, including repeated clocks and zero weights.

Take R=K[g] with gamma=g and K=Q or F_5. Let D=12g²−6g+1, M=2g(1−3g). They are degree two and not proportional since constant terms differ. Thus D does not divide M. The factored identity forces w=1−2g. At this w, T=J and N=h(u−m1), so
J=b3 a32 u(w−v),   J=b4 a43 a32 u,
b3 v(v−u)(v−w)=h(u−m1).

The cubic P=24J is irreducible in F_5[g], since its residues at g=0,1,2,3,4 are 1,1,4,1,3. It is primitive over Z with leading coefficient nonzero mod 5, so also irreducible over Q. The factorization of J forces each factor b3,a32,u,w−v to be a nonzero constant or a constant times J. In particular u is constant or a constant times J. Hence J does not divide u−m1, since m1 is nonconstant linear; it also does not divide h, of degree two. If either b3 or w−v were a multiple of J, the N identity would contradict this. Both are therefore nonzero constants, and v=w−constant has degree one. If u is constant, the left member of N has degree two and the right degree three. If u has degree three, the left degree four and the right degree five. Both impossible. This rules out every four-stage tableau. Fewer stages can be padded by unused gamma-diagonal stages. The constructive upper bound shows the exact minimum is five over both polynomial rings. Examples use a prescribed nonzero nonunit diagonal, not a freely chosen diagonal.



---

### The universal five-stage order-four construction has a unit grade-five defect, with no exceptional characteristic branch

The five-stage prescribed-common-diagonal construction from 18:55 UTC is stronger and simpler than previously recorded. Its single original tableau works for exact order four over **every** nonzero commutative unital ring with 24 invertible, including characteristic 11 and mixed residue characteristics. No alternate quadrature construction is required.

Use the original clocks c=(gamma,gamma−1/3,1/3,1/2,2/3), weights b=(0,0,3/2,−2,3/2), t=gamma−1/2, and d=(0,0,t²+t/3,t²−1/12,t²−t/3−1/6). The original proof gives F=Ac=gamma²*1+2gamma*(c−gamma*1)+d=c²−(c−gamma*1)²+d (componentwise squares).

On the three nonzero-weight stages, direct subtraction gives F3=1/12, F4=1/6, F5=1/4, independently of gamma. Consequently
b^T C² Ac = (3/2)(1/9)(1/12) − 2(1/4)(1/6) + (3/2)(4/9)(1/4) = 7/72.
The tree of order five consisting of a root with two leaf children and one two-vertex chain child has density 10 and requires 10 b^T C² Ac = 1. The cleared defect is therefore **−1/36**, a unit in every ring under consideration. This is an unconditional explicit exactness certificate, also after any nonzero base change. It supersedes the earlier grade-five bush defect −11/216 and characteristic-11 alternative. The original constant-determinant construction and sharp lower examples are unchanged.

Independent polynomial-arithmetic check mod 11 gave the same grade-five C²Ac defect 7 (the reduction of −1/36), even though the bush defect vanishes. The rational identity above proves the result in all characteristics, not merely a modular test.


---

### Exact prescribed order-four classification for ALL semilocal rings and all zero-dimensional rings

A single four-stage construction now handles mixed residue-field behavior without patching different algebraic clock charts. Consequently over any nonzero commutative unital ring R with 24 invertible and absolutely flat Jacobson quotient R/Jac(R), the exact prescribed-common-diagonal order-four minimum is **3 if P(gamma)=1−12gamma+36gamma²−24gamma³=0, otherwise 4**. In particular this includes every semilocal ring and every Krull-dimension-zero ring. The four-stage construction has a unit cleared grade-five bush defect. The sharp five-stage arbitrary-ring theorem and polynomial-ring counterexamples from the preceding result remain intact.

**Unified formula.** Retain h=gamma²−gamma+1/6, m1=1/2−gamma, J=P(gamma)/24, w=1−2gamma=2m1. Choose parameters s,r with r a unit, and put
u=(w s−h r)/2, v=(w s+h r)/2.
Require that u,v,u−w,v−w,u−m1 are units. Define
b3=(u−m1)/(v r(v−w)),
b2=(m1−v)/(r u(u−w)),
b4=1/2+h(s−3/2)/[(u−w)(v−w)],
b1=1−b2−b3−b4.
Require b4 and the cleared bush defect 5 b^T c^4−1 to be units, where c=gamma*1+(0,u,v,w). In contrast to the previous local proof, there is NO division by w, h, J, or v−u, so the same identities hold across mixed residue fields.

**Quadrature proof.** The first four moments are satisfied algebraically:
- b2 u+b3 v=−h(u+v−w−m1)/[(u−w)(v−w)]. Since u+v=w s, adding b4 w gives m1.
- b2 u(u−w)+b3 v(v−w)=(u−v)/r=−h. This is the required second moment minus w times the first.
- b3 v(v−u)(v−w)=h(u−m1)=m3−(u+w)m2+uw m1. Thus the third moment follows by testing x(x−u)(x−w).
Consistency is by definition of b1.

Use the same row expansion as previously: set
d3=J/[b3(w−v)], d4=(h−b3d3)/b4,
a21=u, a32=d3/u, a31=v−a32,
a43=b3(w−v)/b4, a42=(d4−a43 v)/u, a41=w−a42−a43,
all diagonals gamma.
Then the d-moments b3d3+b4d4=h and b3 v d3+b4 w d4=E follow from w h−E=J. The final order-four equations follow from b4 a43 d3=J and u h+b4 a43 v(v−u)=h m1=L, since v−u=h r. All eight conditions hold without cancellation of nonunits.

**Choose the parameters in every residue field.** Such a field has characteristic zero or at least 5. In each field use the following choices, ensuring all denominators, b3,b4 and the bush defect are nonzero.

- If w≠0 and h≠0: choose u avoiding 0,w,m1. Then choose v avoiding 0,u,w and the at most one zero of the numerator for b4 (its value at v=w is h(u−m1)≠0). Also avoid the at most one zero of the cleared fifth bush moment, whose slope in v is 5h(u−m1); in characteristic 5 the defect is automatically −1. This is the same field-size argument as before, at most four excluded values in F5 and at most five in larger fields. Set r=(v−u)/h and s=(u+v)/w; the unified formulas equal the unique four-node quadrature.
- If h=0: necessarily w≠0. Choose u avoiding 0,w,m1, set v=u, r=1, s=2u/w. The two repeated middle weights cancel, b1=b4=1/2 and the bush defect is −1/36.
- If w=0: gamma=1/2 and h=−1/12. Choose u≠0 and r=−2u/h, so v=−u; s remains free. Then b2=b3=1/(24u²). The cleared fifth bush defect equals −1/16+5u²/12, independent of s. There are at most two excluded nonzero u in characteristic other than 5, and none in characteristic 5. Finally choose s to avoid the one zero of b4, whose slope h/(uv) is nonzero.

For any semilocal ring, choose s,r simultaneously in its finitely many residue fields by the Chinese remainder theorem, then all required quantities are units in R. No idempotent decomposition or consistency between separate algebraic charts is needed.

**Extension to absolutely flat Jacobson quotient.** Let S=R/Jac(R). An absolutely flat commutative ring has each principal open D(a) equal to D(e) for some idempotent e: locally at a prime the localization is a field; alternatively the defining identity a=a²b gives e=ab. For each point of Spec(S), lift the chosen s,r from its residue field to S. The finite nonvanishing tests (including cleared numerators of b4 and the defect) remain valid on a principal neighborhood of that point. Quasi-compactness gives a finite cover, and the associated idempotents admit a finite disjoint idempotent partition subordinate to it. Combine the local constant parameter lifts using that partition, then lift the resulting s,r to R. All tests remain units because they are nonzero modulo all maximal ideals of R. The universal formulas do not require lifting idempotents themselves. This applies to semilocal rings, whose Jacobson quotient is a finite product of fields, and to all zero-dimensional rings, whose reduced Jacobson quotient is absolutely flat. For the latter standard fact: if S is reduced with all primes maximal, S_m is a field for every maximal m. For each a, (a)+Ann(a)=S because otherwise some maximal ideal containing both would have a/1=0 in its field localization yet no annihilator outside the maximal ideal. Choose e=ba with 1−e in Ann(a); then e²=e and (a)=(e), yielding absolute flatness.

The three-stage necessity and sufficiency from the earlier ring-general theorem supply the exact lower bound. This does not assert a four-stage formula for arbitrary rings, or change any ordinary real minimum.

**Independent testing:** 4,040 ring/diagonal cases across 36 prime and composite moduli (primes F5 to F97, prime squares/cubes, mixed products including 1001). Selected only s,r in residue fields and combined them using CRT, then independently checked all eight conditions and the unit grade-five defect. All passed, including 536 mixed cases where w vanishes in some but not all residue fields. The distinct residue-field parameter searches had 23 w=0 cases, 22 h=0 cases, and 1,010 other cases. Written proof plus exact arithmetic, not Lean verification.


---

### Complete ordinary stage-minimum classification through order four over every admissible coefficient ring

The earlier prescribed-common-diagonal analysis immediately resolves ordinary (freely chosen common diagonal) strict SDIRK minima through order four, with explicit rational tableaux over the minimal localization. Unlike over the reals, the ordinary strict SDIRK minimum can be three rather than two at order three, and four rather than three at order four. The exact ordinary ERK and DIRK minima through order four are unchanged over every nonzero commutative unital ring R with p! invertible.

Order | ERK | DIRK (zero diagonals allowed) | strict SDIRK
1 | 1 | 1 | 1
2 | 2 | 1 | 1
3 | 3 | 2 | 2 if R contains a square root of 3, otherwise 3
4 | 4 | 3 | 3 if P(gamma)=1−12gamma+36gamma²−24gamma³ has a root in R, otherwise 4

This table refers to exact order as well as at least order. If p! is not a unit, no order-p tableau exists in a nonzero ring. Both root conditions are meaningful in nonreduced rings, and any satisfying diagonal is automatically a unit: for order three the equation gamma²−gamma+1/6=0 gives gamma(1−gamma)=1/6; for order four the cubic has constant 1. Thus the table is unchanged whether strict means nonzero or unit common diagonal. The order-three equivalence is (6gamma−3)²=3 with inverse gamma=(3+sqrt(3))/6. Necessity at orders three and four is exactly the earlier prescribed-diagonal classification, not a new lower-bound technique.

**Compact rational attaining tableaux.** For DIRK order three take A=[[0,0],[1/3,1/3]], b=(1/4,3/4). Its clocks are (0,2/3); b^T c=1/2, b^T c²=1/3, b^T Ac=1/6, and cleared order-four bush defect is −1/9. For DIRK order four take
A=[[0,0,0],[1/4,1/4,0],[0,1,0]], b=(1/6,2/3,1/6).
The clocks are (0,1/2,1), and Ac=(0,1/8,1/2). Then b^T Ac=1/6, b^T CAc=1/8, b^T Ac²=1/12, b^T A²c=1/24, and Simpson quadrature gives all bush conditions through order four. Cleared fifth bush defect is 1/24, a unit.

For strict SDIRK order three, specialize the prior three-stage construction to gamma=1/2 and v=1:
A=[[1/2,0,0],[2/3,1/2,0],[3/2,−1/2,1/2]], b=(9/8,−3/8,1/4).
The grade-four cleared chain defect is (up to sign) P(1/2)=1. This construction uses only 6-invertibility and works regardless of whether the quadratic has a root.

For strict SDIRK order four use the following compact specialization of the unified 19:55 UTC four-stage formula:
A=[[1/2,0,0,0],[1/2,1/2,0,0],[−3/2,1,1/2,0],[1/3,−1/2,1/6,1/2]], b=(1/6,1/6,1/6,1/2).
The clocks are (1/2,1,0,1/2); Ac=(1/4,3/4,1/4,−1/12). The quadrature after combining the repeated half-clock is Simpson, and the other four order-four conditions hold by direct multiplication (b^T Ac=1/6, b^T CAc=1/8, b^T Ac²=1/12, b^T A²c=1/24). The cleared fifth bush defect is 1/24. In particular the prior five-stage arbitrary-ring sharp theorem applies only when the diagonal is prescribed, not to ordinary freely chosen SDIRK.

For orders one and two use backward Euler (exact order one) and implicit midpoint (exact order two, cleared third bush defect −1/4). ERK uses forward Euler, explicit midpoint, classical three-stage Kutta and classical RK4, with denominators supported on p!; their cleared next tall-tree defect is −1 by explicit nilpotence. Ordinary DIRK lower bounds through four are already in the ring-general table.

Consequences: over Q and the localization Z[1/p!] the ordinary strict SDIRK minima for p=1,2,3,4 are 1,1,3,4; over every real closed field they are 1,1,2,3. The cubic has no rational root because its primitive integer form is irreducible modulo 5 (all five residues nonzero). Over any ordered field, the actual root-membership criteria, not real closure alone, determine attainment. These distinguish upper-bound transfer from lower-bound transfer exactly in the small-order cases under consideration.


---

### Exact finite-field and finite-ring ordinary SDIRK minima through order four, expressed by congruences

Last hour's root-membership table admits a particularly clean arithmetic classification. Over a finite field F_q with characteristic neither 2 nor 3, ordinary strict SDIRK minimum at order three is 2 exactly when **q ≡ ±1 (mod 12)**, otherwise 3; at order four it is 3 exactly when **q ≡ ±1 (mod 9)**, otherwise 4. In the attaining cases the respective common-diagonal equations have exactly two or three distinct roots. Over every finite nonzero commutative ring with 24 invertible, the corresponding smaller minimum is attained exactly when the congruence holds for the size of **every** residue field; no additional nilpotent obstruction exists.

**Order four proof.** The established cubic criterion is P(gamma)=1−12gamma+36gamma²−24gamma³=0. Set y=3(2gamma−1); the condition is y³−9y−9=0. This is equivalent over any 6-invertible ring to t³−3t+1=0 via the mutually inverse polynomial substitutions
t=2−y²/3, y=t²−t−2.
Indeed modulo t³−3t+1, y²=6−3t and y³=9y+9. Conversely modulo y³−9y−9, y⁴=9y²+9y and y⁶=81y²+162y+81; substitution gives t³−3t+1=0 and t²−t−2=y.

In an algebraic closure of F_q choose z with z+z⁻¹=t (solve z²−tz+1=0). Then t³−3t=z³+z⁻³=−1, so z³ is a primitive third root of unity and z is a primitive ninth root of unity. Conversely every primitive ninth root yields such t. Since the two roots of z²−tz+1 are z and z⁻¹, t belongs to F_q precisely when Frobenius fixes or exchanges them, i.e. z^q=z or z⁻¹, equivalent to q ≡ ±1 mod 9. There are six primitive ninth roots, forming three different inverse pairs, so exactly three diagonal roots in the attaining case. If q is not ±1 mod 9, the minimum extension degree that permits a root is 3: the group of units mod 9 modulo signs has order 3. This gives a conceptual identification of the rational cubic diagonal field as the real cubic subfield of the ninth cyclotomic field. There is no requirement for the field itself to contain the ninth root of unity, only the real trace.

**Order three proof.** The quadratic criterion is existence of r with r²=3. Again write r=z+z⁻¹ in an algebraic closure. Then z²+z⁻²=1, giving z⁴−z²+1=0 and z⁶=−1. Its order is exactly 12 because the only smaller possibility compatible with z⁶=−1 is 4, which would force 3=0. Conversely a primitive twelfth root yields r²=3. Frobenius fixes the inverse pair precisely if q ≡ ±1 mod 12. In that case there are two square roots and hence two diagonals. Otherwise the minimum extension degree is 2. This also follows directly from the quadratic character of 3.

**Finite rings.** Every finite commutative ring has nilpotent Jacobson radical J, and R/J is the product of its finite residue fields. For either root equation, the derivative at a root is a unit in each residue field: for r²−3 use 2r, and for t³−3t+1 use 3(t²−1), since neither t=1 nor t=−1 can solve the cubic in admissible characteristic. A root modulo J therefore lifts uniquely to R. Explicitly, starting from a lift a, replace a by a−f(a)/f'(a); the residual ideal squares at each step and eventually vanishes. The derivative remains a unit. Uniqueness follows from f(a)−f(b)=(a−b) times an element reducing to f'(a) modulo J. The same argument applies to arbitrary rings with nilpotent Jacobson radical and to algebraic root lifting in Henselian local rings. For a finite ring with m maximal ideals, the number of possible diagonals at the smaller stage count is 2^m or 3^m if every residue field satisfies the congruence, and zero otherwise. All these diagonals are units by the earlier root criteria.

**Independent arithmetic replay.** Tested all residues for both original gamma polynomials in all 301 primes between 5 and 1999. Both congruences and root counts agreed for every prime. The Frobenius argument proves the prime-power cases without computation; the nilpotent lifting proof handles the complete finite-ring extension. Written algebraic proof rather than Lean certification.


---

### All minimum-stage strict SDIRK tableaux through orders three and four are classified over arbitrary rings

The root criteria and cyclotomic description from the preceding runs imply a stronger structure theorem for the actual attaining coefficients, not just stage counts. Over any connected nonzero commutative ring R with 24 invertible, if the real minimal stage count is attainable, then there are exactly two ordered tableaux at p=3,s=2, and exactly three at p=4,s=3. Over disconnected rings, these are freely chosen on finite clopen pieces (idempotent partitions). This applies to nonreduced rings; no assumption of finite cardinality, localness, or Henselianity is needed once a root exists.

**Order-three uniqueness at each diagonal.** Earlier necessity gives h=gamma²−gamma+1/6=0 and two-stage shifted clocks (0,u). The first and second shifted quadratures force b2 u=m1=1/2−gamma and b2 u²=m2=1/6. Since m1²=1/12 is a unit, u=m2/m1=2m1 and b2=1/2, b1=1/2 are uniquely forced. Thus the entire ordered tableau is unique at each diagonal. Quadratic roots correspond to r²=3 via gamma=(3+r)/6. If r exists, the two roots r,−r have a unit difference 2r. Any other solution is their idempotent mixture because (X−r)(X+r) factors into comaximal factors.

**Order-four splitting and explicit root rotation.** The preceding argument identifies the diagonal equation with f(t)=t³−3t+1=0 via y=3(2gamma−1), t=2−y²/3 and inverse gamma=1/2+(t²−t−2)/6. Starting from any root t, set
t1=t, t2=t²−2, t3=2−t−t².
These are all roots: f(t²−2)=(t³−3t)²−1=0. Applying the same map t→t²−2 a second time gives t3 because t⁴=3t²−t, and applying it a third time returns t1 (or use the root sum identity). The three sum to zero. Every pair difference is a unit: t1−t2=−(t−2)(t+1), and f(2)=f(−1)=3 is a unit, implying both factors are units by polynomial division. Applying this argument to the cyclically rotated roots treats the other pairs. The same identities give f(X)=∏(X−ti): the monic cubic has all three roots with pairwise unit differences, hence each factor divides successively.

This also proves that whenever one root exists, the entire cubic splits over R, even in arbitrary positive-dimensional nonreduced rings. For every other root r, the evaluation homomorphism R[X]/(f)→R factors through R×R×R by Chinese remainder. Equivalently, the unique idempotent partition is e_i=∏_{j≠i}(r−t_j)/(t_i−t_j), with e_i e_j=0 for i≠j, ∑e_i=1, and r=∑e_i t_i. Conversely any such partition gives a root. The unique three-stage tableau per gamma from the three-stage classification in [the prescribed-diagonal ledger](PRESCRIBED-COMMON-DIAGONAL.md) then classifies every minimum-stage order-four tableau. The notation “connected ring” means no idempotents other than zero and one; in that case exactly one e_i can be 1, so there are exactly three tableaux. Analogous two-factor CRT gives exactly two at order three.

**Simultaneous attainment field.** In characteristic zero the minimal field extension of Q containing the necessary diagonals for both orders is Q(sqrt(3), ζ9+ζ9⁻¹), of degree 6, since the quadratic and irreducible cyclic cubic degrees are coprime. This is the maximal real subfield of Q(ζ36): it contains the real traces of ζ12 and ζ9, and its degree is φ(36)/2=6. Thus every characteristic-zero field attaining both real minima contains a copy of this degree-six field. No transcendental coefficients are needed. Over F_q, simultaneous attainment occurs precisely for q≡±1 mod 36 (combine the preceding congruences). The smallest extension degree attaining both is lcm(d2,d3), where d2 is 1 or 2 from the mod-12 trace condition and d3 is 1 or 3 from mod 9. This gives only 1,2,3,6 and matches the characteristic-zero compositum picture.

These are written identities, not Lean verification. They are structural refinements of the earlier table, not new ordinary real numerical minima.


---

### Symmetric output quadrature saves one more stage at every even prescribed-diagonal order

The translated-grid construction from 2026-12-07 23:55 UTC, refined to exact order on 2026-12-08 01:55 UTC, can save one more stage at each even order p≥4 over every nonzero ring with p! invertible, for any prescribed common diagonal gamma. The uniform exact-order upper is p(p+1)/2−2 instead of p(p+1)/2−1. This is a refinement of the elementary generic construction, not a claim of sharper ordinary real minima or the special p=4 five-stage result.

Keep all preceding grade-2 through grade-(p−1) interpolation blocks, comprising 2+3+...+(p−1) stages. The final block need not have p clocks. Write p=2m+2 and choose p−1=2m+1 clocks c_j=1/2+a j, j=−m,...,m, where a is any unit. The previous grade-(p−1) block still supplies exact row interpolation through degree p−2 at every new clock via the original formula:
a_(new,j)=integral_0^c ell_j(X)dX−gamma ell_j(c), with diagonal gamma.
Thus all final stages are exact elementary-weight stages through grade p. The output weights are the ordinary integrated Lagrange basis on the final p−1 clocks. They integrate degree p−2 by construction. Reflection c→1−c permutes the clocks and preserves the algebraic integration functional, so the weights are symmetric. As 2 is a unit, the centered odd monomial of degree p−1 integrates to zero both exactly and in the quadrature. Hence the quadrature is exact through degree p−1 and the tableau has order at least p.

**Exactness without any additional stages.** It is enough to try the finite list a=1,...,p−1, all units. In centered coordinates x=c−1/2 the node polynomial is q_a(x)=x∏_(j=1)^m(x²−a²j²). The interpolation polynomial for x^p at those nodes is x^p−xq_a(x), of degree at most p−2. The cleared next bush defect, using centered moments, is
E(a)=2^(−p)−(p+1) sum b_j(c_j−1/2)^p
=2^(−p)+(p+1) sum_(k even, 0≤k≤p−2) [x^k](xq_a(x)) 2^(−k)/(k+1).
This equals the raw cleared bush defect 1−(p+1)sum b_j c_j^p because all lower-degree moment identities hold. No division by p+1 is present in the expression. As a polynomial in a, E has degree at most p−2 and leading coefficient (p+1)(−1)^m(m!)²/12. This is p+1 times a unit. If all p−1 evaluations were zero, the Vandermonde matrix on a=1,...,p−1 would be invertible (integer differences at most p−2), forcing every coefficient to vanish. The leading coefficient would force p+1=0, but then E=2^(−p), a unit. Contradiction. Thus one candidate realizes exact order p over R. Locally one candidate has a unit failure witness, by reducing the same proof modulo the maximal ideal. Globally a nonzero witness is guaranteed; a single a with unit witness over all residue fields is not claimed.

The new stage count is (2+...+(p−1))+(p−1)=p(p+1)/2−2. For odd orders the prior translated-grid budget stays unchanged. The p=4 special construction of 2026-12-08 18:55 UTC is much sharper (five stages and unit witness), and is not superseded.

**Independent arithmetic replay:** all 274 admissible even-order/prime pairs p=4,...,30 and prime q≤101 had at least one candidate with a surviving cleared bush defect. The general Vandermonde argument proves the ring result. Written proof and exact modular arithmetic, not Lean certification.
