# The three-copy degree-five old bank needs eight physical rows

**Scoped obstruction.** In the exact old/late architecture of the reproducible real \(8+13\) DIRK14 construction, the old bank cannot be replaced by seven physical rows while keeping degree-five scalar reproduction and the same three genuine integrated copy contracts. This holds even if the replacement is allowed decoded defects already below size six, and does not assume \(C(2)\), fixed clocks, positive weights or the higher reverse-gate identities. It is not a general exclusion of seven-old constructions with a different decoder or copy interface, nor a lower bound of 21 for unrestricted DIRK14.

## 1. The exact old-copy interface

Use an actual ordinary lower triangular old matrix \(A_o\), with \(c=A_o\mathbf1\). In grade rooted size minus one, let \(F_j\) be the span of the actual old stage columns of grades at most \(j\) minus evaluations of their canonical scalar monomial models. This definition does not require any assumption that the scalar evaluation subspace intersects the defects trivially. Attaching a leaf or a unary root gives \(CF_j,A_oF_j\subset F_{j+1}\), where \(C=\operatorname{diag}(c)\).

Suppose a linear decoder \(D:\mathbb R^s\to\mathcal P_5\) reproduces all degree-at-most-five scalar polynomials: \(D[p(c)]=p\). Suppose there are three distinct actual copy clocks \(0,a,b\). At each corresponding copy row \(k\), assume both literal linear identities hold for every old input \(v\):
\[
              (Dv)(c_k)=v_k,\qquad (JDv)(c_k)=(A_ov)_k ,
              \qquad Jp(x)=\int_0^x p(y)\,dy .
\]
Finally assume these three copy rows are scalar-exact on rooted stage columns through **size seven** (grade six). These are exactly the [old-bank properties](../dirk13-two-free-copy-eight-bank/README.md#construction-and-proof) used in the [published width-21 fold](../dirk14-twenty-one-restored/README.md#literal-fold-and-all-order-proof). No condition at any other old row is imported. In particular the decoder need not be assumed already exact on any nonbushy rooted column.

For \(v\in F_5\), both \(v\) and the pure \(A_ov\in F_6\) vanish at the three copy rows. Thus \(JDv\in\mathcal P_6\) has both value and derivative zero at \(0,a,b\). Since the three clocks are distinct,
\[
           JDv\in\mathbb R\,[x(x-a)(x-b)]^2,\qquad
           D(F_5)\subseteq \mathbb R\big([x(x-a)(x-b)]^2\big)' .
\]
Reproduction makes \(D\) surjective onto dimension six, and requires at least six distinct old numerical clocks. If \(s\le7\), \(\dim\ker D\le1\), hence this copy-interface argument gives \(\dim F_5\le2\).

## 2. Two invariant pure directions cannot absorb three nonzero clocks

In fact, on any literal lower triangular old bank with at least three distinct nonzero clocks, \(\dim F_5\ge3\). To see this put
\[
         g_2=A_oc-c^{\odot2}/2,\qquad
         g_3=A_oc^{\odot2}-c^{\odot3}/3 .
\]
They are actual members of \(F_2,F_3\). Let \(d\) be the first physical nonzero clock, and \(e\) the first different nonzero clock, both nonzero. On every \(d\)-row before the first \(e\)-row all physically available nonzero clocks are \(d\), so \(g_3-dg_2=d^3/6\) there. In particular \(F_4\ne0\). If \(\dim F_4=1\), this vector spans \(F_4\) and both its \(C\)- and \(A_o\)-images are in that line. The \(C\)-eigenvalue must be \(d\), by its value at the first \(d\)-row. The zero \(A_o\)-read at the first \(e\)-row therefore kills the sum of all its taps into earlier \(d\)-rows, since their pure values equal the same nonzero constant. Both \(g_2,g_3\) are then zero at that \(e\)-row; the remaining numerical inputs are all zero except for the self clock \(e\). Its diagonal would have to be both \(e/2\) and \(e/3\), impossible. Hence \(\dim F_4\ge2\).

If \(\dim F_5\le2\), necessarily \(F=F_4=F_5\) is a two-dimensional \(A_o,C\)-invariant subspace. Because \(C\) is diagonal, projection to any single clock preserves \(F\) by polynomial spectral interpolation on the distinct clocks. The \(d\)-projection of \(g_3-dg_2\) belongs to \(F\) and has equal nonzero values on the \(d\)-rows strictly before the first \(e\)-row. If all of \(F\) were zero at that \(e\)-row, the same tap-sum argument (now using \(A_oF\subset F\)) would again give incompatible diagonals. Thus \(F\) has a nonzero value at the first \(e\)-row. The dimension-two spectral splitting is exactly one line on \(d\) and one on \(e\), each nonzero at its first row. Let \(f_d,f_e\) be their generators with those first entries normalized to one. In particular \(F\) vanishes on all other clocks, including zero.

By causality \((A_of_e)\) is zero at the first \(d\)-row, so \(A_of_e\) has no \(f_d\)-component. Let \(u\) be the \(f_e\)-coefficient of \(A_of_d\). Write \(k_d,k_e\) for the coefficients of \(g_3-dg_2\) on the \(d\)-line and \(g_3-eg_2\) on the \(e\)-line, respectively. The first \(d\)-row gives \(k_d=d^3/6\).

Induct in literal row order up to the first third nonzero clock. At a \(d\)-row \(w\), by the induction hypothesis every available \(e\)-entry of \(f_e\) is one. Hence the tap sum into earlier \(e\)-rows is \((A_of_e)_w=0\). The identity for \(g_3-dg_2\) at \(w\) gives \(k_d f_d(w)=d^3/6\), so \(f_d(w)=1\). At an \(e\)-row \(w\), every available \(d\)-entry is one, so its tap sum into the \(d\)-rows is \(u f_e(w)\). Thus at \(w\),
\[
          k_e f_e(w)=e^3/6+d(d-e)u f_e(w).
\]
At the first \(e\)-row this gives \(k_e-d(d-e)u=e^3/6\); it follows that \(f_e(w)=1\) at every such row. Zero clocks contribute nothing to these equations and are outside the two pure lines. This proves the two literal indicator values throughout the stated prefix, including repeated clocks and arbitrary signs of taps.

At the first third nonzero clock \(r\), both \(A_of_d,A_of_e\) have zero value because they belong to \(F\), killing separately the tap sums into \(d\) and \(e\). Both \(g_2,g_3\) vanish there as well. The only possible nonzero numerical contributions to the scalar first and second moment rows at \(r\) are thus its own diagonal, again giving the inconsistent \(r/2,r/3\). This proves the pure-rank assertion without assuming any sign, stage-order hypothesis or decoder.

Reproduction in §1 gives at least six distinct clocks and hence at least three distinct nonzero clocks. The two bounds on \(\dim F_5\) contradict each other if \(s\le7\). The actual published eight-row bank shows that eight is attained for its regular copy clocks. Therefore simply saving one old row of the \(8+13\) construction is impossible under this exact interface. Removing a late row, changing the copy contract, or moving to a different old/late architecture is not decided by the argument.

No arithmetic is executed.
