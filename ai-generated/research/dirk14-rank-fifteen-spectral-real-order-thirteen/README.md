# An exactly order-thirteen, twenty-stage real DIRK tableau with size-eight rank fifteen

The [sixteen-dimensional case](../dirk14-fifteen-mark-lobatto-four-measured-collision-exclusion/README.md) is impossible at order fourteen on this scalar chart. The [rank criterion](../dirk14-fifteen-mark-rank-drop-two-control-criterion/README.md) isolated two independent changes that could evade its premise. Here we realize their simultaneous zero with an actual lower-triangular tableau. Its size-eight Butcher weight vectors span **fifteen** dimensions, not sixteen. All seven scalar and four marked primitive requirements of the order-fourteen search continue to hold. The tableau has **exactly order thirteen**; the unrestricted real order-fourteen interval remains unchanged.

## Make the first nine rows rank-compatible by construction

Use the same monic quintic \(P\), linear \(Q\), four measured and five virtual nodes, and three prescribed Lobatto marks as in the [preceding construction](../dirk14-fifteen-marks-four-measured-real-order-thirteen/README.md). Write the real clocks among the first nine marked rows in chronological order as
\[
   (1-u)s,\quad us,\quad s,\quad as,\quad bs,\quad z .
\]
Here \(u=(5-\sqrt5)/10\); \(z\) is the ninth-stage clock. Let \(B_5\) be the monic product for the first five of these six sites, \(B_6=(x-z)B_5\), and put
\[
       M_n(v)=\sum_{B_n(x_i)=0}\frac{v(x_i)}{f_iB_n'(x_i)},\qquad n=5,6.
\]
Since \(M_5(v)=M_6((x-z)v)\), one can couple the two successive physical stages. Seek constants \(\lambda,\beta\), with \(\beta\ne1\), satisfying the five linear-functional identities
\[
    M_6(Jp)=\lambda(Jp)(s)+\beta M_5(p)
        \qquad (p\in x(x-s)\mathbb R[x]_{\le4}),\qquad Jp(x)=\int_0^xp(t)\,dt.     \tag{1}
\]
This is a condition on the actual early clocks and marks, not a claim of existence based solely on counting parameters.

To see why (1) imposes the desired rank, consider a missing size-seven input \(E=p(\mathbf c)+q(C)\mathbf f+dh\) vanishing through row nine. Its marked polynomial has degree at most three and \(p\) is in the domain of (1). On the five marked sites of \(B_5\), \(p_i=-f_iq_i\), so \(M_5(p)=0\) by cardinal interpolation. Thus the two functionals in the rank criterion obey \(M(E)=\lambda L(E)\) exactly. One nonzero \(L\) remains; the checked size-eight minor also proves the resulting rank is exactly fifteen.

The same choice makes row eight causal. The three old size-six inputs that vanish through row six have normalized scalar parts \(N,xN,-x(x-1)(2x-1)/180\), where \(N=x(x-1)(x^2-x+1/5)\). All their scalar primitives vanish at the inlet endpoint, equivalently \(Jp(s)=0\) in unscaled coordinates. Let \(E\) be a combination also vanishing at stages seven and eight. Then \((C-zI)E\) is a size-seven input vanishing through row nine. Rank compatibility applied to its scalar part \((x-z)p\) gives \(M_6(J[(x-z)p])=\lambda J[(x-z)p](s)\). Apply (1) separately to \(Jp\), which also vanishes at zero and \(s\). Integration by parts,
\[
       J[(x-z)p]=(x-z)Jp-J^2p,
\]
now yields \((1-\beta)M_5(Jp)=0\). Hence \(M_5(Jp)=0\): the five values \(-Jp(x_i)/f_i\) on \(B_5\) admit a cubic interpolant. This is precisely the eighth-stage compatibility. Indeed the first four values on the three inlet sites and stage seven already determine that cubic for the combination \(E\); the mixed low corrections used at seven were chosen for exactly those values. The fifth value at eight is therefore correct. Independent stage-seven and stage-eight inputs supply the corresponding physical row, and the nonsingular three-input minor at nine completes the first nine rows. The export verifies all nine low actions on the actual rows.

## A real tenth and eleventh stage with the full primitive

Keep the canonical seven-scalar/four-marked primitive of the earlier construction. For the three inputs \(p_j=x(x-s)v_j,\ q_j=(x-s)x^j\), where the quartics \(v_j\) are determined by the five earlier non-\(s\) marked sites, put
\[
    R_j=(Qp_j+Pq_j)/B_6 .
\]
The \(R_j\) are a basis of the quadratics. On rough sites the input triple is proportional to \((R_j(x))\), and the output triple is proportional to the canonical quartics \((U_j(x))\). The scaled target \(U_j\) on the five virtual roots \(\zeta\) satisfies
\[
 U_j(\zeta)=\frac{Q(\zeta)^2}{B_6(\zeta)}
       \left[(Jp_j)(\zeta)-\chi(\zeta)(Jp_j)(s)\right].
\]
All five virtual roots are simple real numbers, and neither real nor virtual nodes used as divisors collide.

Add the third inlet mark and the two tenth-stage proportionalities to (1). The eight unknowns are \((s,m,a,b,z,\beta,\lambda/10^7,c_{10})\). The orthogonality and two other inlet marks already specify \(P,Q\) by linear equations. Solve the resulting eight equations by contraction on a box of radius \(10^{-150}\); the preconditioned displacement is below \(10^{-330}\), the derivative infinity norm below \(10^{-90}\), and the center Jacobian determinant exceeds \(3.29\cdot10^{23}\). In this branch
\[
  (s,m,a,b,z,\beta,\lambda/10^7,c_{10})
  \simeq(.652524,.058487,.893032,.526212,.366761,2.317564,-4.250021,.149192).
\]
The tenth mark is nonzero, and its clock is not a zero of \(P\) or \(Q\). One must check this: a different apparent crossing occurs at a common root of the two polynomials and cannot be used. At eleven use the sign-changing simple root \(c_{11}=.345682254\ldots\) of the determinant of \(R(c_{10}),R(x),U(x)\), after removing the forced factor \((x-c_{10})^2\). Thus the first two nonzero primitive images are causal. The third independent input becomes available at twelve. The cardinal argument of the earlier construction proves all eleven moments exactly, not just numerically.

## Close order thirteen on the changed geometry

Eight rough clocks have now been prescribed through stage eleven. Choose two more anchors and replace the five virtual \(P\)-node weights by fifteen rough weights using the same residue formula \(b_i=\kappa Q(c_i)^3/[P(c_i)G'(c_i)]\), where \(G=B_{10}(P+\kappa D)\) and \(D\) is the prescribed quartic interpolant at the five virtual roots. Keep the four true measured weights. At stage 17 take the largest virtual root plus .002. Choose stages 18 and 19 and the other two late rough clocks by the [terminal cubic and last-five tests](../dirk14-fifteen-marks-four-measured-real-order-thirteen/README.md). The four-variable contraction on radius \(10^{-82}\) has displacement below \(10^{-100}\), derivative norm below \(10^{-69}\), and center determinant in \((-80.22,-80.21)\); the remaining two fresh roots have separate sign-changing brackets. All fifteen nonzero individual marks are at distinct rough clocks. There are fourteen positive, five negative, and one zero output weight.

Here is why the earlier terminal argument remains sufficient after the size-eight rank drops. Preserve the complete rows \(d_0=d_1=0,\ d_2=\gamma\ell,\ d_3,\ell A\in\operatorname{span}(\ell,\ell Y)\) as before. The known fourteen size-eight vectors and one missing primitive have an invertible physical minor on coordinates **1 through 15**; the other two primitives belong to their span by (1). Thus every size-eight vector is specified by its first fifteen entries, without needing a free terminal coordinate. The seven-row repair of \(d_4,\ell YA\) on this space can have only one acausal entry, at row 14, column 15. Up to scale there is just one relevant input vanishing through row 14. Its five rough entries at 15–19 satisfy the four marked annihilations by construction, hence have the same cardinal shape as in the earlier last-five test. This input may now have a nonzero terminal coordinate. That changes nothing: the unique relation on the six remaining rows has scalar polynomial \(K\) with \(K(1)=0\), and its transferred integral \(\int_c^1K(t)\,dt\) also vanishes at 1. The terminal coordinate contributes zero to both sides. The imposed last-five test therefore sets the forbidden correction to zero. Invertibility on rows 14–20 supplies all other corrections.

The [ordinary order-thirteen product and extension proof](../dirk14-unmarked-terminal-real-twenty-stage-order-thirteen/README.md) now applies with the same exact low actions and marked/scalar budgets. In particular this is an existence proof before numerical replay of individual trees. Independently, all 20,299 original rooted-tree residuals through order thirteen enclose zero with absolute bound below \(7.29\cdot10^{-38}\). At order fourteen
\[
     \mathbf b^\top\! C^5 A\mathbf c^{\odot7}-1/112
         \in(3.40780,3.40781)\,10^{-10}.
\]
Thus the example does not settle the twenty-stage order-fourteen question. The sixteen known polynomial/marked/singleton vectors through size nine and the first additional primitive already admit a nonzero 17-dimensional minor, a useful constraint on the next repair. Run `python -B replay.py` with python-flint and the pinned predecessor research packets beside this one. `tableau15r.tableau()` returns the actual clocks, weights, defect, hidden singleton and full lower-triangular matrix first. This packet is not a Lean-native proof.
