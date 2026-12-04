# Physical chronology at the marked C(2) fifteen-row equality

**Necessary conditions.** In the real ordinary width-twenty order-14 rank \((e_6,e_7,e_{11})=(12,14,20)\) with a genuine terminal axis in \(E_7\), suppose the terminal-zero \(M_7^0\) has exactly fifteen live physical nonterminal rows, denoted by \(R\). Then the uniquely weighted proper clean row at \(a\) has at least three different preceding proper live clocks distinct from \(a\), but at most eight distinct preceding live clocks in all. Of the five other interior Lobatto clocks, only the possible live pole of the pure head can precede it. If the actual grade-four pure space equals the two-axis invariant core \(F_4=U\), the two literal unweighted clean axes are exactly physical rows 2 and 3, with distinct nonzero clocks, and physical row 4 is a proper live row. All their outside taps occupy one common line. If the cubic defect is nonzero only at row 2, row 4 is exactly a Simpson row. This is a chronology theorem, not an exclusion of the marked equality itself.

Use the [actual clean axes and cardinal coefficients](../dirk14-width-twenty-marked-c2-fifteen-clean-cardinal-rigidity/README.md). Put \(U=\operatorname{span}(\mathbf e_u,\mathbf e_v)\) for the two actual unweighted clean axes. The other rows outside \(R\) are the genuine first row of clock zero, the weighted proper row of clock \(a\), and the terminal row of clock 1. With \(D=L'_7/56\) and \(P=D/(x-a)\), the pure head satisfies \(w_i L(c_i)=-P(c_i)\) on \(R\), with nonzero affine \(L\). All pure values through \(F_7\) vanish on the three weighted clean/terminal rows. The actual terminal column is zero. In particular this applies to all genuinely low-degree primitives and the actual pure columns \(A\mathbf e_u,A\mathbf e_v\).

## 1. A physical clean proper row lies within a small clock window

The original scalar primitive equations at row \(a\) give \(A T(c)=JT(a)\) there for every \(T\in\mathcal P_6\). The actual taps to the two clean unweighted axes are zero because \(A\mathbf e_u,A\mathbf e_v\in F_7\). The only possible contributing column clocks are the initial zero, earlier live clocks, and \(a\) itself. If there are at most two earlier distinct live clocks \(\lambda\) different from 0 and \(a\), the polynomial
\[
                   T(x)=x(a-x)\prod_{\lambda}(x-\lambda)^2
\]
has degree at most six, vanishes on every contributing clock, and has strictly positive integral on \([0,a]\) because \(a>0\). Contradiction.

For the upper cut take the true clean lift \(v_a=\mathbf e_a+\gamma_a\mathbf e_s\in E_6\), of scalar profile \(H_a=xP/(aD'(a))\), where the subscript \(a\) on \(\mathbf e_a\) denotes this single physical row. Since \(A\mathbf e_s=0\), its true primitive on \(R\) is both \(A_{i,a}\) and \(JH_a(c_i)+w_iQ(c_i)\), for a polynomial \(Q\) of degree at most three. Consequently every earlier live clock is a root of
\[
                         L\,JH_a-PQ .
\]
Its degree is at most eight. It is not the zero polynomial: at any root \(\xi\) of \(P\) where \(L(\xi)\ne0\), the [fixed ordered Lobatto primitive gate](../dirk14-width-twenty-marked-c2-lobatto-clean-axis-support/README.md) gives \(JH_a(\xi)\ne0\). At least four such roots are available. Furthermore a preceding live row at any root \(\xi\) of \(P\) must have \(w_i\ne0\) since \(JH_a(\xi)+w_iQ(\xi)=0\). By the actual head relation, \(L(\xi)=0\), and this can happen at only one of the five numerical clocks.

In the cyclic signed case there are at most two live rows at any one clock and at most one such repetition. Thus the physical weighted proper row occurs no later than row 12 in the fifteen-simple-clock case, or row 13 in the double-pole case (at most eight, respectively nine, earlier live physical rows plus the initial origin and the two unweighted axes).

## 2. An invariant grade-four core occupies rows 2 and 3

The literal grade-four cap is \(F_4\subset U+\mathbb Rw\), while \(F_3=\mathbb Rh\subset U\). This section assumes \(F_4=U\), not just the rank \(f_4=2\). It holds, for example, if \(f_4=2\) and \(h,Ch\) are independent, or if \(f_4=2\) and \(Ah\) is both supported on \(U\) and independent of \(h\). A rank-two space with a moving direction is not covered.

Assume that paid invariant equality \(F_4=U\). If its two axes have at most one distinct nonzero numerical clock \(r\), take the first nonzero clock \(z\) outside them; such a clock exists (at the weighted clean proper row, for example). Before it all physical clocks are 0 or \(r\). The polynomial \(T=x(x-r)\) kills that actual prefix. The true grade-four commutator \(K T(c)\) is zero outside \(U\), so its value \(-A_{ii}^2T(z)\) must vanish. This makes both primitive reads of \(T,xT\) vanish there. Their deviations from the scalar primitive vanish there as well, belonging to the actual \(F_3,F_4\). As in the cardinal packet, these two scalar mismatches give the impossible \(r/z=2/3=3/4\). The two axis clocks are therefore distinct and both nonzero.

The first proper physical row must be one of the axes and its \(h\) entry is nonzero. For every exterior row, the taps to the two axes annihilate the fixed \(h\) vector because \(Ah\in F_4=U\). Before the second axis, this forces the tap to the first axis to vanish. An exterior proper row before the second axis would then be the first exterior proper row and have no preceding contributing proper clock, contrary to the two exact primitives of \(x,x^2\) at a nonzero clock. An additional exterior origin before the second axis is impossible too: take the first such after the true initial origin. Its only possible preceding proper row either has not appeared or is the first axis, to which the tap is zero. Every rooted evaluation of positive grade is therefore zero there, by recursion on tree size with the lower triangular row, and matches the exact scalar evaluation at zero. Every pure correction is then zero there. The grade-six lift of the initial origin would give \(D(0)=1\) there, rather than its actual value zero. These facts force the two axes to be rows 2 and 3.

Row 4 cannot be the weighted clean proper row by §1 and cannot be the terminal. If it is a live origin, its two exact reads at \(x,x^2\) force both taps to rows 2 and 3 to vanish by the nonzero determinant \(c_2c_3(c_3-c_2)\). The same rooted-evaluation argument excludes it. Thus row 4 is proper and live.

## 3. The exact one-column Simpson edge

Continue to assume the paid \(F_4=U\). Outgoing Hermite at its invariant rank two, together with the actual grade-five cap, gives \(F_5=U+w\mathcal P_1(c)\). Thus on every exterior row the actual two taps have the form \(w_i(m_0+c_i m_1)\), and both fixed coefficient vectors annihilate \(h\) by \(Ah\in U\). If \(h\) is nonzero only at row 2, the entire exterior column of row 2 is zero. Write \(v=c_3\ne0\) and \(z=c_4\ne0\). The exact primitives at \(x,x^2,x^3\) at row 4 can only read the clocks \(0,v,z\). If \(z=v\), even the first two moments are inconsistent. Otherwise the exact primitive of \(x(x-v)(x-z)\), which vanishes at all three sampled clocks, gives
\[
                -z^3(z-2v)/12=0 .
\]
Therefore \(z=2v\); the exact quadratic moments now give
\[
                         A_{4,(1,2,3,4)}=(v/3,0,4v/3,v/3).
\]
This edge is a stated exact requirement, not a new upper or lower bound.

## Replay

Both modes check the fixed degree budgets, the conditional zero-axis/first-live determinants, and the four literal Simpson identities. The earlier full symbolic ordered-pair primitive gate is pinned separately. No signed weight or zero diagonal is excluded except where a genuine local consequence above requires it.
