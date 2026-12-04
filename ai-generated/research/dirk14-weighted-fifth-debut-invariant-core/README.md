# A real invariant pure grade-five core still has the refunded fifth-debut obstruction

**Transfer theorem.** In a real ordinary lower triangular Runge–Kutta tableau of order at least ten, let \(U\subset F_5\) be any actually clock-invariant pure subspace. The three true grade bands
\[
   F_5=U+\mathbb Rw,\qquad F_6\subset U+w\mathcal P_1(c),\qquad
   F_7\subset U+w\mathcal P_2(c)
\]
are impossible. In particular \(U\) does not need to be spanned by disjoint class indicators. Grade is tree size minus one. The theorem uses no special terminal row, individual weight sign, or nonzero diagonal assumption. It is a reusable mathematical transfer of the [refunded fifth-debut obstruction](../../lower-bounds/proof-dependencies/dirk_grade_five_single_head_refunded_fifth_debut_through_seven_20261123.md).

## 1. A causal linear projection, not a folded method

Because \(U\) is invariant under the actual diagonal clock \(C\), split it by clocks using spectral interpolation. Echelon-eliminate each component at its earliest pivots within that clock, subtracting their true linear combinations before deleting the pivot coordinates. Write \(\pi\) for this projection, \(E\) for zero reinsertion, \(Q=I-E\pi\) for the projection onto \(U\), and \(X\) for the retained diagonal clock. Then \(Q\) commutes with \(C\), \(X\pi=\pi C\), and \(B=\pi AE\) is lower triangular in retained order. Each pivot subtraction only changes later physical coordinates. Put \(v=\pi\mathbf1\), \(h=\pi w\). No coordinate of \(v\) is assumed to be one or nonzero. The sum functional induced by the original \(\mathbf b^\mathsf T\) exists because \(U\) is pure. It measures
\[
                       \ell(v X^k)=1/(k+1),\qquad 0\le k\le9 .
\]

The exact primitive projection correction is
\[
                     B\pi z-\pi Az=-\pi A Qz\in h\mathcal P_1(X)
\]
since \(AU\subset F_6\). For \(K_A=CA-AC-A^2\), its projected replacement \(K_B=XB-BX-B^2\) differs on a projected input only by
\[
                    \pi(AU+CAU+A^2U)\subset h\mathcal P_2(X).
\]
This follows by expanding \(E\pi=I-Q\), using \(CQ=QC\); in particular terms with extra factors of \(Q\) still land in the image of \(AU\). The identities \(CA\) and \(A^2\) advance the true grade-five core by at most two, exactly the paid budget.

Consequently for \(m=5,6\), \(\deg P\le m\), \(\deg q\le m-5\), the actual projected reads are
\[
                B(vP-hq)-vJP\in h\mathcal P_{m-4}(X),
       \qquad K_B(vP)\in h\mathcal P_2(X)\quad (\deg P\le5).
\]
Here \(Jp(x)=\int_0^x p\), and all polynomial products are coordinate evaluations. The inherited grade-five, grade-six and grade-seven identities justify these expressions; the correction is in the displayed one-head bands. None of these statements asserts that \(B,v,\ell\) is an ordinary Runge–Kutta tableau.

## 2. The weighted fifth-debut proof

The projected scalar moments guarantee at least five distinct nonzero clocks supporting \(v\). Otherwise the polynomial \(x\prod_{i}(x-z_i)^2\) of degree at most nine vanishes at all scalar-live rows, but its ordinary integral is strictly positive. Use the first physical appearances of the first five distinct nonzero scalar-live clocks \(z_1,\ldots,z_5\); a witness row means one with \(v_i\ne0\), not simply the first row at that numerical clock. At a witness set the head amplitude to \(h_i/v_i\). Put \(V_t=\prod_{i\le t}(x-z_i)\).

The first three witness amplitudes are nonzero by the same actual diagonal refund: \(v xV_{t-1}\) vanishes on the entire preceding prefix, even at additional head-only rows. At its pivot the commutator is minus the diagonal squared times its nonzero input. If its head were zero, the diagonal would vanish and every \(v xV_{t-1}P\), \(\deg P\le t-1\), would give zero primitive at that clock. Rescaling to that nonzero clock and applying the fixed \(x\)-Gram is a contradiction. The fifth scalar witness is explicit as well: the commutator on \(v xV_4\) is zero at the first four witnesses by the actual zeros of the input, so its degree-two multiplier is already zero from the first three nonzero amplitudes. It is therefore zero at the fifth physical pivot as required.

In the three/four witness cuts (prefix through the pivot), or the five witness cut (strict prefix, then its explicit pivot), impose actual zeros of \(vP-hq\). Charge a numerical value once in \(D\) if any of the following occurs on the relevant prefix:
1. two nonzero scalar entries at that value have differing head-to-base ratios;
2. at the origin a nonzero head sees the zero scalar polynomial;
3. a zero-base row has a nonzero head at that value, even if the value has no scalar witness.

Set \(q=0\) at all charged values and impose one normalized input equality at each proper scalar witness. This makes the *entire* indicated prefix zero, including all repeats and every intervening head-only row. The space of input pairs with \(P(0)=0\) has dimension at least
\[
                        m+\max(0,\deg_{\rm cap}q+1-|D|)-t ,
\]
where \(t=3,4,4\) in the three cases respectively (four earlier input witnesses for the fifth pivot). Projection to \(P\) is injective because at least three normalized witness amplitudes are nonzero and \(\deg q\le1\). When the \(B\)-image is zero, the primitive satisfies \(vJP=hR\) on the required output prefix, with the same charged zeros for \(R\): it is forced at every head-only row, weighted ratio split or charged origin. Consequently the output rank in the scalar witness evaluations is at most \(\max(0,m-3-|D|)\), with \(m=5,6,6\) respectively. The finite count leaves a nonzero kernel in each case, uniformly in the number of charges. At the fifth pivot the extra read is justified by its explicit diagonal, not by requiring an input zero there.

This gives exactly the original divided-difference identities with the normalized witness amplitudes replacing the raw ones. At three and four witnesses the primitives in the kernel are \(x^2 V_t g\), \(\deg g\le1\); at five the exact form is \(\lambda x^2 V_5\), \(\lambda\ne0\). In particular the latter makes the fourth witness amplitude nonzero and gives the two Hankel null relations of the fixed refunded proof. From this point every calculation in the [original polynomial skeleton](../../lower-bounds/proof-dependencies/dirk_grade_five_single_head_refunded_fifth_debut_through_seven_20261123.md) involves only the five distinct nonzero clocks and these normalized amplitudes, not the scalar base or any zero-weight raw coordinates. For the last primitive reads \(v xV_4,v x^2V_4\), the earlier scalar inputs again vanish even at all zero-base interveners, and the fifth witness is explicit. Hence the same final comparison applies: normalizing the fourth clock to one, the residual determinant is \((x-1)^2/252\), nonzero at the distinct fifth clock. This is the required contradiction for the projected test system, and hence for the original pure bands.

## Exact replay

The separate paths check the rank gaps in the charged cuts (the remaining cases stabilize when all multiplier degrees have been spent), and the final nonzero determinant identity. The true causal projection, generalized weighted prefix conditions and original algebraic skeleton are the mathematical argument, not a whole-tableau Lean statement.
