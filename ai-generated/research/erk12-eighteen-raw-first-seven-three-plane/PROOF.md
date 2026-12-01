# The lone later raw stage in the wholly raw internal-exact-eight chart

Status: written proof with exact symbolic coefficient receipts, not yet Lean checked. Together with the previously checked-in first-eight two-plane analysis, this removes strictly positive numerical raw-origin debit from the entire wholly-raw exact-eight width-18/order-12 chart. It does not exclude the chart itself or improve the unconditional stage bound.

## The two actual restriction spaces

Use the original order-twelve tableau and notation E_j,F_j of the companion first-eight proof. There are exactly eight nonorigin zero weights, and their pure sextic F6 is wholly raw. The already checked stage-count theorem gives at least seven such zeros before the first nonzero living clock. In this note exactly seven precede it; write k for the one remaining zero-weight physical index, and i,j for the actual first two distinct nonzero living abscissae. In particular i<k and i<j. Normalize abscissae by x=c_i≠0 and write y=c_j/x≠0,1.

Let K_j be the numerical E_j kernel of restriction to the origin plus *all* eight raw coordinates. Its injective scalar model and the three-clock Hermite argument still work if a raw lies later: each vector in K5 vanishes at every raw coordinate, independent of the timing. Therefore dim K5=2, with evaluation at i,j an isomorphism to K², and dim K6=4. In particular restriction to all nine selected positions is onto in E5 and E6.

If the literal vector e_k is in F6, the first-eight analysis applies without change to its scalar two-plane S=model(K5). The only step that had needed all raw positions early was JS⊆model(K6). The genuine normalized advance of a K5 vector is zero at the origin and the seven older raws, and subtracting its coordinate at k times the pure vector e_k makes it zero there as well without changing its polynomial model. The first/second moment equations were already exact on K5. This branch has the same candidate ratios as the first-eight analysis, and cannot have positive debit by the same exact Legendre receipt.

We now work in the complementary case e_k∉F6, so no actual pure coordinate axis is available. Let U_j be the E_j kernel of restriction to just the origin and the seven older raws. Dropping the single row k from the prior onto maps gives dim U5=3 and dim U6=5. Their scalar model maps are injective: any scalar-zero original vector lies in F_j, hence is raw, and vanishes on all raw predecessors other than k; a nonzero such vector would be a nonzero multiple of e_k, contrary to e_k∉F6 and F_j≤F6.

Write S'=model(U5) and W=model(U6). Multiplication by actual diagonal c/x and the true A/x both take U5 into U6 and induce X· and J on polynomial models. For A/x, all older selected raws precede the first nonzero living clock; each of their original predecessors is either selected or living at zero clock, and the true U5 vector evaluates to zero on both. In particular
  dim S'=3, dim W=5, S'+XS'+JS'⊆W,
and every P∈S' is anchored, deg P≤5, with ℓ(P)=(JP)(1)=0 paid at the actual first receiver. These are about the numerical kernel on the older eight original physical coordinates, not the smaller all-raw kernel.

## The four possible three-planes

Let r=(r1,...,r6) be a nonzero coefficient functional annihilating S'+XS'+JS' in the six-dimensional anchored polynomial space of degree ≤6. On coefficient columns of degrees 1 through 5, the three rows
  u=(r1,...,r5), v=(r2,...,r6), Dv=(v_i/(i+1))_{i=1}^5
all annihilate S', as does ℓ=(1/2,1/3,1/4,1/5,1/6). Their common possible row space has dimension two. If v and Dv are dependent, the distinct diagonal entries imply v has support at most one. If v=0 then u has only a nonzero first entry, giving the extra restriction coeff_X P=0. If v is supported at j<5, u has a nonzero entry at j+1 and at most one other entry (position one), incompatible with span(ℓ,e_j): a coordinate outside {1,j,j+1} forces the ℓ coefficient to vanish. If v is supported at 5, u only has its possible first entry, which must vanish in span(ℓ,e_5); the extra restriction is coeff_{X^5}P=0.

If v,Dv are independent, ℓ belongs to their span, so for constants a,b one has v_i=1/(a(i+1)+b) for each i, with nonzero denominators. Since u is in the same span, for i=2,...,5 one gets constants c,d with
  (i+1)[a(i+1)+b]=(ai+b)[c(i+1)+d].
Both sides have degree at most two in i; equality at four distinct integers is a polynomial identity. If a≠0, its coefficients give c=d=1 and b=a, so the extra functional is ℓ(XP)=0. If a=0, v is constant nonzero, and the extra functional is P(1)=0. Thus the four possibilities are exactly the anchored subspaces of degree ≤5 described by ℓ(P)=0 plus one of
  coeff_X P=0; degree P≤4; P(1)=0; ℓ(XP)=0.
The third case is impossible because its subspace K5 has evaluation at i,j an isomorphism and in particular not identically zero at i.

## Why the late raw must feed the actual second receiver

If k were after the second receiver, or A_{jk}=0, its advance equation on all of S' would be (JP)(y)=αP(1), with α the normalized sum of original second-row entries from earlier living x stages. This is impossible for y≠0,1 in each of the three planes that remain. The first plane (coeff_X zero) contains the derivative of X³(X−1)²; the degree-≤4 plane contains the derivative of X²(X−1)². These test P(1)=0 but have a nonzero primitive at y. In the two-moment plane use the derivatives of X²(X−1)²(X−1/2) and X²(X−1)²(X²−2/7): the added moment holds because the integral of each primitive is zero (symmetry and the degree-two beta moment), P(1)=0 for each, yet their primitives cannot vanish together at y except 0 or1. Thus i<k<j and the exact normalized direct coefficient ρ=A_{jk}/x is nonzero.

Write τ(P) for the actual physical evaluation at k of the unique numerical U6 vector with scalar model P∈W. This is a genuine linear functional on W, justified by the scalar injection before doing any coefficient rank argument. Let f=ρτ, d=c_k/x, μ=ρλ, where λ is the normalized sum of original k-row coefficients on earlier nonzero-weight old x stages. Then for every P∈S',
  f(P)=JP(y)−αP(1),
  f(XP)=d JP(y)−η P(1),  η=dα,
  f(JP)=μ P(1).
The first equation is the actual second living row; the only raw predecessor not in the older mask is k. The second is the actual diagonal coordinate at k. The third is the actual k-th advance, whose only possible predecessor values on U5 are P(1) at living old x stages (the old raw inputs and all zero-clock living inputs vanish). Repeated old x stages are included in the sums defining α and λ, without assumptions on the individual coefficients.

## The finite linear calculation, without any division in y

In the three surviving templates the five-dimensional W is respectively
* all polynomials of degree ≤6 divisible by X²;
* all anchored polynomials of degree ≤5;
* all anchored polynomials of degree ≤6 with ℓ=0.

Indeed S'+XS' is already five-dimensional: in each case S' and XS' have dimension three and their intersection has dimension one. In the first two cases the intersection is XP with three available monomials for P and two independent moments ℓP and ℓ(XP). In the last case it is XP with four available monomials and three independent moments ℓP,ℓ(XP),ℓ(X²P) (a finite Cauchy minor). This also proves W equals the indicated space, not just contained in it.

Choose the following bases P_1,P_2,P_3 for S', and coefficient coordinates for W:
* coeff_X zero: X³−3X²/4, X⁴−3X²/5, X⁵−X²/2; coefficients of degrees 2,...,6 in W.
* degree ≤4: X²−2X/3, X³−X/2, X⁴−2X/5; coefficients of degrees 1,...,5.
* two moments: X³−6X²/5+3X/10, X⁴−6X²/5+2X/5, X⁵−8X²/7+3X/7; coefficients of degrees 2,...,6 (degree one is determined by ℓ=0).

Let p=P(1), jP=JP(y), and square brackets denote the five indicated coefficients in W. For each of these three basis polynomials, append these three rows to a 9×9 system M(y) with right-hand side B(y), for unknowns five dual coefficients of f followed by (α,d,η,μ):
  ([P], p, 0, 0, 0)                    RHS jP
  ([XP], 0, −jP, p, 0)                 RHS 0
  ([JP], 0, 0, 0, −p)                  RHS 0.
Here treating η as a separate unknown only weakens the three exact equations; it is restored below.

RECORD.py verifies the following polynomial left witnesses q with qM=0, without dividing by y, y−1, or any abscissa:
* coeff_X zero: q = (−4(y−1), −4(2y+1), −8(y−7), 10(y−1), 5(y+2), 5(y−16), −6(y−1), −6, 36). Its qB is −y⁴(y−1)³.
* degree ≤4: q = (−3(y−1), −3(2y+1), −3(2y−11), 8(y−1), 4(y+2), 4(y−13), −5(y−1), −5, 25). Its qB is −y³(y−1)³.
* two moments: q = (−10(y−1)(7y−3), −10(7y²+2y−3), −20(7y²−34y+15), 15(y−1)(7y−3), 5(7y²+14y−9), 10(7y²−70y+33), −7(y−1)(7y−3), −21(2y−1), 126(2y−1)). Its qB is −y³(y−1)³(7y−4)(7y−3)/6.

Thus the only surviving case is the two-moment plane and y=3/7 or 4/7. The same receipt verifies direct rational row combinations at these special values, not a numerical solve:
* y=3/7 forces d=1, η−α=72/16807, contradicting η=dα.
* y=4/7 forces d=0, α−η=384/16807, μ=0. Hence η=0, the actual later raw has c_k=0, the aggregate from old x into k is zero (ρ≠0), and the aggregate from earlier living x into the second stage, divided by x, equals 384/16807.

These are nonvacuous necessary statements about the remaining zero-debit case; they do not infer e_k∈F6.

## The full scoped origin-debit conclusion

If the numerical raw origin rank debit is positive, the already checked axis-free origin theorem forces b0=0 and every physical living clock to be a root of the actual shifted Legendre degree-six polynomial. There are nine physical living weights; by the signed nonunit score floor in the real case these pool into all six interior Gauss nodes, with no per-entry sign or tape assertion. The first-eight ratio receipt, independently repeated here for 3/7 as well, rules out ratios between nonzero roots at 1/2, 3/7, 4/7 and at either root of 14y²−14y+3. Thus all-eight-before-first is impossible under positive debit; so is seven-before-first, whether or not the additional pure singleton is present. The already checked exact-eight lower bound on the first prefix leaves no other actual chronology. Therefore, in the wholly raw exact-eight width-18/order-12 chart, there is no positive raw-origin debit. The arithmetic ratio exclusion is characteristic-zero algebraic, not restricted to ℝ.

With zero debit, the finite first-two ratios and the actual causal late-raw constraints remain; the exact-eight chart is still not excluded.
