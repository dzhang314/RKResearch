# An early second inactive mask cannot be an ordinary repeat

## Scope and precise residuals

Work in the normalized live-signed rank-ten \(\delta=0\) low last-double DIRK14 chart of the preceding forward restriction. In particular the two actual inactive classes \(I_0,I_1\) debut in that order, the cubic \(g\) is a clock eigenvector with \(g_0\ne0\) at the first nonzero physical raw in \(I_0\), and \(f_5=3,\ F_4=\mathbb Rg+\mathbb R u,\ F_5=\mathbb Rg+u\mathcal P_1(C)\). Write \(g_1\) for the constant \(g\)-value on \(I_1\).

Project only the first cubic line \(\mathbb Rg\) in forward chronology, as specified below. Count distinct nonzero scalar-present clocks in the actual projected prefix through the first raw of \(I_1\).

* **Distinct mask clocks**, or same clock with \(g_1=0\). If the second mask's numerical clock is an already observed active clock, its debut is impossible with at most two proper scalar labels. With three proper labels, it is still impossible unless its clock is the unique possible zero of the affine primitive error for the three-label hull.
* **Same mask clock and \(g_1=g_0\).** The second mask's projected scalar is zero. Its debut is impossible with at most two proper scalar labels. With three proper labels, it still requires that common mask clock to be the same single affine error root, whether or not an active row at the same clock was already observed.

This does not exclude a fresh numerical fourth label, any same-clock case with \(g_1\notin\{0,g_0\}\), or the stated three-label exceptional root. The earlier four-clock timing still holds. No unrestricted stage change is claimed.

## The actual one-line projection and its exact reads

Let \(i_0\) be the first nonzero cubic raw, of clock \(a_0\ne0\). On retained raws use
\[
              (\pi x)_i=x_i-\frac{g_i}{g_0}x_{i_0}.
\]
Let \(E\) reinsert zero at \(i_0\). This is a causal clock-respecting linear quotient: any nonzero \(g_i\) is at the clock of \(i_0\) and no earlier than it. Thus \(T_0=\pi A E\) is lower triangular. Write \(v=\pi\mathbf1,\ h=\pi u\) and \(Y\) for the retained clock. The literal first zero row is unaffected and has \(v=1,\ h=0\); the ordinary scalar moments survive since \(b^\top g=0\).

Since \(Ag\in\mathbb Rg+\mathbb R u\), put \(\pi Ag=\kappa h\). The true scalar input \(vY^m\) loses exactly \(\kappa a_0^m h/g_0\) beyond the projected original scalar error. Let \(a\ne0\) be the first actual retained proper label with nonzero \(v\). Before this row, the exact original \(C(2)\) read in \(T_0(vY)=vY^2/2-\kappa a_0 h/g_0\) gives \(\kappa h=0\) by causality. Use the actual literal zero and first proper \(a\) rows as donors, with a row \(l\) satisfying \(l(v)=1/g_0,\ l(vY)=a_0/g_0\), and put
\[
                            N=T_0+\kappa h l .
\]
The change is causal, pays the first two scalar reads, and gives the cubic scalar error \(d=\kappa a_0(a-a_0)h/g_0\) because \(F_3=\mathbb R g\). A zero coefficient would make the first proper diagonal both \(a/2\) and \(a/3\), so the coefficient is nonzero. The true \(F_4,F_5\) give constant and affine multipliers of \(d\) for scalar inputs of degrees three and four. The true \(Au\in F_5\) makes the first marked read \(Nd=dU_0(Y)\) with \(\deg U_0\le1\); the omitted-g and donor corrections only add constant multiples of \(h\). No degree-five scalar read is asserted at the first row of \(I_1\).

In this projection every older active raw has scalar \(v_i=1\), and every retained copy of \(I_0\) has \(v_i=h_i=0\), by true class constancy and the normalization by \(g_0\). No row of \(I_1\) precedes its own debut. Consequently **all** actual scalar-zero rows strictly before that debut have zero head, even if they are retained mask duplicates at the first mask's numerical clock. The current row may be scalar zero in the same-\(g\) branch; its head is tested below rather than assumed zero.

## A single possible ambiguous label

On the prefix through the proposed debut, with \(m\) distinct proper scalar-present clocks, use the individual scalar hull \(H(y)=y\prod_{j=1}^m(y-a_j)\). It annihilates the actual column \(vH(Y)\) throughout that prefix. For \(1\le m\le3\), the paid scalar bank gives
\[
                   v_i JH(Y_i)+d_i\,T(H)(Y_i)=0
\]
there, with \(T(H)\) a polynomial of degree at most \(\max(0,m-2)\). This polynomial is nonzero; otherwise \(JH\) would vanish at all the proper scalar witness labels and at zero, with derivative \(H\) zero there also, exceeding its degree. Thus for \(m\le2\) it is a nonzero constant; for \(m=3\) at most one numerical label can have \(T(H)=0\). At each other label all scalar/head observations have the one fixed head/scalar ratio, and a zero scalar forces zero head. With \(m=0\) the same head-zero conclusion follows directly from the true cubic read on the identically zero causal positive-power input \(vY^2\).

Suppose first \(g_1=0\) and the debut matches a previously observed active label outside the possible exceptional root. Its scalar is one and its matched head equals the older row's head. Compare their actual tap sums over each scalar-present numerical label, placing missing earlier taps equal to zero. There are at most four such labels including zero. The scalar reads of degrees zero through three give equality of their tap sums by the distinct-label Vandermonde, because both local scalar and head entries match. At every nonexceptional label the marked tap sums therefore also agree, including at every scalar-zero/head-zero row described above. If an exceptional label exists its marked tap sum still agrees: the exact first marked read gives equality of the **total** marked tap sum, leaving only that one numerical label. Thus images of every \(vY^m,hY^k\) that is needed to represent the projected \(E_5\) inputs agree at the two rows. This is pooling actual matrix taps, not replacing them by numerical output weights.

Now instead suppose \(g_1=g_0\) at the first mask clock and that clock is not exceptional. The proposed debut has projected scalar zero, so the same true scalar hull forces projected head zero. The scalar tap sums are now all zero, from its genuine degree-zero through degree-three scalar reads. The marked tap sums also vanish, using proportionality at nonexceptional labels and the exact first marked read to kill the sole possible exceptional sum. Thus \(N(\pi E_5)\) vanishes at that raw. This reasoning does not require a preceding active stage at its clock.

## Pull back to the actual grade-six trace

Precisely \(\pi E_5\) is spanned by \(v\mathcal P_5(Y)+h\mathcal P_1(Y)\), by the original scalar plus \(F_5\) split and the clock-respecting quotient. For every actual \(x\in E_5\),
\[
                    \pi A x=N\pi x+\kappa h\bigl(x_{i_0}/g_0-l(\pi x)\bigr).
\]
Thus the correction agrees at the two equal-head rows in the first case, and vanishes at the scalar/head-silent current row in the second case. For \(g_1=0\), both compared rows are outside the support of \(g\), so projection leaves their actual evaluations unchanged. Their actual \(E_5\) traces already agree, since the clock and \(u\) value agree and \(g=0\) at both. Their actual \(AE_5\) outputs now agree as well. For \(g_1=g_0\), zero projected \(E_5\) and \(AE_5\) mean exactly equality of the actual evaluations with \(i_0\), not equality to a substituted virtual row. In both comparisons nonunary grade-six roots have only lower-grade positive factors, each with the same values, so their products agree. All actual \(E_6\) data therefore agree. The original actual \(E_{10}=\sum_{j=0}^4 C^j E_6\) at the common clock gives equal actual \(E_{10}\) trace, contradicting that \(I_1\) is a distinct true class.

For comparison, if \(g_1/g_0\notin\{0,1\}\) at the same clock, this last pullback would only be an affine mixture, which need not preserve the grade-six product \(g^2\). That case is not included.

## The explicit three-role exceptional clock

When there are three prior distinct proper scalar witnesses, normalize their first clock to one, and denote the next two by \(t,z\). The usual pre-third observation argument above and the paid first mark give the exact third square relation \(Gz=t(t+1)\), \(G=-t^2+4t-1\); only the local identity of that square proof is used, not its Jacobi hull assumptions. In these normalized coordinates the sole possible ambiguous clock is the zero of the affine multiplier
\[
  T\bigl(y(y-1)(y-t)(y-z)\bigr)
  =\frac{6(t-1)^2y-t(t+1)+5(2t-1)(2-t)z}{10(2-t)} .
\]
The guards \(2t-1,\ 2-t\ne0\) are paid by the original two-row argument. If the repeated clock is an already weighted \(s=0,1,t,z\), its exceptional condition forces respectively
\[
 3t^2-7t+3=0,\quad
 5t^3-6t^2+4t-1=0,\quad
 t^3-4t^2+6t-5=0,\quad
 t^2-3t+1=0 .
\]
For the nonzero labels this follows by \(JH(s)=0\) and substituting the paid third square; for zero it follows by evaluating the displayed affine multiplier. These are necessary restrictions only. In particular the prior analytic \(p7\) argument for the last quadratic used a separate Jacobi hull assumption and is not imported here.

## Exact direct dependencies

packet<TAB>manifest_sha256
dirk14-width-twenty-low-nineteen-live-pool-delta0-covariance-and-ordinary-mark	1141e7a72ac49033f602087eb0c5a6233f5fc8c7a6f1e1b6a9a0e3ea20fbbc98
dirk14-width-twenty-low-nineteen-delta0-second-mask-forward-cut-and-reverse-root	a0fe14b37567d2662f04f79ac7b1dd3535d8822424d95f766c482d83b8c6852d
dirk14-width-twenty-low-nineteen-ranktwo-terminal-one-lobatto-third-weighted-complete	102b8548643fbd9bdf20d8f2bfb29c28be78e9f6a5b4fb08b983274595302c43
dirk14-width-twenty-low-nineteen-ranktwo-third-clock-square-terminal-origin	8e2701fdb7f13bc57fe08e727937a13d7cdb4c17eb40d53b0a8dee1b91619014

The last two pins are used for their explicitly local scalar/marked equations and square identity only. This proof has no numerical or Lean execution and makes no unrestricted stage claim.
