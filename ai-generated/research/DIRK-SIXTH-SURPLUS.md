# A grade-six surplus for linear word order

**Claim.** For either word filtration of a lower triangular method
of order \(p\ge12\) over a field with \(p!\ne0\),
\[
                      f_6\ge f_3+4.
\]
Here words mean the time-dependent affine linear conditions; no
product of two pure columns is used. The proof also applies to
the ordinary forward pure spaces. It is written mathematics, not
a new Lean certificate.

Write \(N,Y,v\) for the causal primitive, diagonal clock and
constant column: \(A,C,\mathbf1\) forward,
\(A^{\mathsf T},I-C,\mathbf b\) with coordinates reversed
backward. The opposite constant gives a functional \(S\).
The [word pairing](DIRK-LINEAR-WORD-BOUND.md#pairing-the-two-filtrations)
gives
\[
 S(Y^i v)=1/(i+1),\qquad S(Y^i F_j)=0\quad(i+j\le p-1).
\]
Here and below scalar moments are used through degree \(p-1\).
The increasing pure spaces \(F_j\) contain
\(NY^{i-1}v-Y^iv/i\) for \(i\le j\), with both \(N,Y\)
advancing one grade. We will exclude three consecutive unit
gains \(f_4=f_3+1,\ f_5=f_4+1,\ f_6=f_5+1\).
Strict growth itself follows from the usual same-clock quotient:
an invariant plateau starting at \(j\ge2\) contains both second
and third primitive defects. In the quotient these vanish, yet
\(Yv\) survives by its scalar moment, imposing distinct diagonals
\(y/2,y/3\) at its first nonzero entry.

**Remove the invariant part.** Neither \(F_4\) nor \(F_5\)
is \(Y\)-invariant. Indeed, to remove any \(Y\)-invariant space
\(K\) inside these pure spaces, decompose by actual clock and
subtract the matching earliest pivot interpolant in each
clock block. Let \(\pi\) delete the pivots after subtraction
and \(E\) reinsert zeros there. Then \(\ker\pi=K\),
\(\pi Y=Y'\pi\) for the retained diagonal, and \(N'=\pi NE\)
remains lower triangular. The functional \(S'=SE\) descends,
so scalar moments are unchanged. The only primitive correction is
\[
 N'\pi z-\pi Nz=-\pi N(I-E\pi)z\in\pi NK.
\]
In particular, if \(K=F_j\) for \(j=4,5\), every projected
scalar primitive discrepancy through input degree four is in
the one-dimensional image of \(F_{j+1}\). At the first two
distinct nonzero clocks \(a,b\) of nonzero projected constant
entry (present by the scalar moments), take
\(P=x(x-a)(x-b)Q\) with \(\deg Q\le1\).
The numerical input vanishes through the second of these
entries. But the two primitive values \((JP(a),JP(b))\)
have rank two: a nonzero kernel member would give three double
roots of a polynomial of degree at most five. This contradiction
proves noninvariance.

Now let \(K\) be the largest \(Y\)-invariant subspace of \(F_5\).
Since the exit kernels of \(Y\) on \(F_5,F_4\) are respectively
\(F_4,F_3\) by the unit gains, \(K\subset F_3\).
Project as just described; suppress primes, replacing each
space by its image. The primitive correction is now in \(F_4\).
On the new \(F_5\) there is no nonzero \(Y\)-invariant
subspace, since its preimage would enlarge \(K\).

Putting \(r=\dim F_5\ge2\) after projection, we have for some
column \(d\)
\[
 F_3=d\mathcal P_{r-3}(Y),\quad F_4=d\mathcal P_{r-2}(Y),
 \quad F_5=d\mathcal P_{r-1}(Y),\quad F_6=d\mathcal P_r(Y).
\]
Negative degrees mean zero. Indeed let \(W_j\) consist of
\(w\in F_5\) for which \(Y^i w\in F_5\) for \(0\le i\le j\).
The map \(w\mapsto Y^j w+F_5\) on \(W_{j-1}\) takes values
in the line \(F_6/F_5\) and has kernel \(W_j\).
Equality of two successive nonzero spaces would make
\(W_{j-1}\) invariant. Thus their ranks are \(r,r-1,\ldots,1,0\).
Pick a nonzero \(d\in W_{r-1}\). Its first \(r\) clock powers
are independent, since an earlier dependence would generate
an invariant subspace. This proves the displayed formulas since
\(W_1=F_4,\ W_2=F_3\) by the unit exits and
\(F_6=F_5+YF_5\).

**A constraint on the clock corrections.** Take the first
\(r\) distinct numerical clocks \(a_1,\ldots,a_r\) supporting
\(d\), at their earliest occurrences with nonzero entry. For
\(1\le j\le5\), let \(\ell_j\) of degree below \(r\) interpolate
\(v_i y_i^j/d_i\) at these pivots; write \(w_j=[x^{r-1}]\ell_j\).
Then \(Y^j v=\ell_j(Y)d\) on the **whole prefix** through
the last pivot. Indeed if a scalar direction independent of
\(d\) were first detected at a nonzero clock \(a\) there,
take a row \(\rho\) on that clock through detection, killing
\(d\) and giving one on \(v\). Because \(NF_5\subseteq F_6\),
\(\rho N\) kills the individual \(d\)-blocks of that prefix
by interpolation at its at most \(r\) labels. Consequently
\(\rho N(Y^j v)=\beta a^j\) for \(j=1,2\) and the same \(\beta\):
all other nonzero-clock blocks are proportional to \(d\), and
zero clocks contribute nothing. The scalar discrepancies belong
to \(F_4\) for these inputs, requiring
\(\beta=a/2=a/3\), impossible. A zero clock causes no condition
on the scalar direction since \(j\ge1\).

For polynomials \(Q\) of degree below \(r\), interpolate the
pivot values of \(N(Q(Y)d)\) divided by the respective \(d_i\),
and take the leading coefficient at degree \(r-1\).
This functional kills degrees through \(r-3\) by \(NF_3\subset F_4\).
On \(\ell_j\), \(1\le j\le3\), it equals
\(w_{j+1}/(j+1)\) by the prefix property and the scalar discrepancies
in \(F_4\). Since
\(\ell_{j+1}=x\ell_j-w_j\prod_i(x-a_i)\), the two highest
coefficients of \(\ell_j\) are \(w_j\) and
\(w_{j+1}-(\sum_i a_i)w_j\). Thus
\[
 \det(w_j,w_{j+1},w_{j+1}/(j+1))_{j=1}^3=0,
 \qquad
 \Delta\coloneqq w_1w_3w_4-3w_2^2w_4+2w_2w_3^2=0.
\]
This extra constraint comes from the **earlier** gain into
grade four, not just proportionality of two exit maps.

**The five-row bank.** Project chronologically along \(F_5\)
using the same pivots, now without asserting that the
interpolant commutes with the clock. Denote this map by \(P\),
its zero-insertion by \(R\). Put \(B=PNR,\ X=PYR\);
\(B\) is lower triangular, \(X\) the retained diagonal clock.
Let \(u=P(Y^r d),\ p_j=P(Y^jv)\). For \(1\le j\le5\),
\[
 p_{j+1}=Xp_j+w_j u .
\]
Write \(\mu\) for the coefficient of \(Y^r d\) in
\(N(Y^{r-1}d)\) modulo \(F_5\). Then \(PN(\ell_j(Y)d)=
\mu w_j u\) since \(NF_4\subseteq F_5\).
The scalar primitive discrepancies lie in \(F_5\) through
input four and \(F_6\) at five. Thus for \(D=B-\mu X\),
\(a_i=1/i-\mu\),
\[
 Dp_j=a_{j+1}p_{j+1}\quad(1\le j\le4),\qquad
 Dp_5\equiv a_6 Xp_5\pmod{\mathbb F u}.
\]
Also \(p_1\equiv XPv\bmod\mathbb Fu\) by \(YF_5\subset F_6\).
The first five inputs \(p_1,\ldots,p_5\) are independent by
pairing a relation in \(F_5\) against \(S Y^i\) for \(0\le i<5\);
the shifted Cauchy matrix has denominators at most ten and
nonzero differences at most four. Retain the earliest five
independent rows and express skipped input rows by earlier
ones. This replaces \(B\) by its usual triangular compression,
retains the diagonal clock and preserves all displayed equations,
including the last one and the anchor (the anchor only needs
row restriction). In particular any three chosen rows cannot
have the same clock: each raw row across \(p_j\) is the
evaluation \(v_i y_i^j-d_i\ell_j(y_i)\), hence at a fixed
clock all such rows span at most two dimensions.

**The obstruction.** Write \(\delta=D_{11}\), \(t=X_{11}\),
\(s_j=(p_j)_1\). The anchor and spanning imply at most one
zero clock: a row supported there and killing \(u\) would
kill all five inputs. Also \(u_1\ne0\), since otherwise the
first row obeys both exact advances and hence, by spanning,
would have \(s_1\ne0,\ t=2B_{11}=3B_{11}=0\), violating
the anchor. Normalize \(u_1=1\); then
\[
 \delta s_j=a_{j+1}s_{j+1},\qquad
 w_j=s_{j+1}-t s_j\quad(1\le j\le4).
\]
A common rescaling of the \(w_j\), or multiplying them by
a geometric progression, preserves \(\Delta=0\).
When \(\delta\ne0\) rescale \(D,X\) by \(1/\delta\) and
\(p_j\) by \(\delta^{-j}\) to set \(\delta=1\).

1. **Zero first diagonal.** If \(\delta=0\), all first entries
   except \(s_1\) vanish unless \(\mu=1/(m+1)\), \(1\le m\le4\),
   in which case \(s_{m+1}\) may survive. With no resonance,
   or with \(m=4\), \(p_3,p_4\) are positive clock powers
   of \(p_2\); at their common first nonzero entry the two exact
   \(D\) equations impose different diagonals. For \(m=1\)
   use \(p_4,p_5\), positive clock powers of \(p_3\); the last
   equation is exact since \(s_5=0\).
   Here and below, if both \(p_j\) and its successor are
   positive clock powers, the clock at their common first
   nonzero entry is nonzero. When an equation advances outside
   this chain its multiplier is zero in the cases just used.

   For \(m=2\), the four corrections are
   \((-ts_1,s_3,-ts_3,0)\), forcing \(s_3=0\) or \(t=0\).
   In the first case use \(p_3,p_4\) from \(p_2\) again.
   In the second, \(Xp_4=p_5\) and \(p_4\) first starts at
   a nonzero clock (the unique zero was first). The exact
   final two equations disagree.
   For \(m=3\), the corrections \((-ts_1,0,s_4,-ts_4)\)
   force one of \(t,s_1,s_4\) to vanish. But \(Xp_2=p_3\),
   \(Dp_2=a_3p_3,\ Dp_3=0\) require \(p_2\) to start at
   a zero clock, not the first row. Thus \(t\ne0\) and
   \(s_1\ne0\) (otherwise \(p_2=Xp_1\)).
   If \(s_4=0\), \(p_3,p_4\) are again positive powers of
   \(p_2\), with distinct imposed diagonals.

2. **Unit first diagonal, no resonance.** Normalize \(s_1=1\)
   and set \(s_{j+1}=s_j/a_{j+1}\) through \(j=4\).
   The determinant criterion becomes
   \[
     0=\Delta=\frac{288(1+\mu t)^2}
     {(2\mu-1)^3(3\mu-1)^3(4\mu-1)^2(5\mu-1)} .
   \]
   Thus \(1+\mu t=0\). On each row write
   \(R_{i,j}=(p_j)_i/s_j\) and extend to \(R_6=DR_5\).
   With \(b=u_i,\ x=X_{ii}\), the equations become
   \[
     R_{i,j+1}=(DR_j)_i=b+a_{j+1}(xR_{i,j}-bt),
        \quad 1\le j\le5.
   \]
   This includes \(j=5\) by taking the last equation's
   error coefficient at row one, without dividing by \(a_6\).

   The first row is constant. On row two the triangular
   recurrence has constant forcing, and on row three affine
   forcing once row two is known to be affine. In these two
   steps respectively put \(l=0,1\). The current sequence
   through \(j=5\) cannot be polynomial of degree \(\le l\)
   by independence. If \(z=D_{ii}\ne0,1\) the sequence
   is a polynomial of degree \(\le l\) plus a nonzero multiple
   of \(z^{j-1}\). Substitution with \(n=j+1=2,\ldots,6\)
   would make
   \(z^{n-2}((1-\mu n)x-nz)\) polynomial of degree at most
   \(l+1\) on these points. Taking \(l+2\) forward differences
   leaves a geometric times affine expression vanishing at
   two or more points, so the affine factor must be identically
   zero (the difference operator on the affine part is invertible
   for \(z\ne1\)). This would give \(x=z=0\).
   For \(z=0\) the polynomial holds from \(j=2\) onward.
   The cleared recurrence has degree \(\le l+1\) on \(n=3,\ldots,6\),
   hence is identical there and at \(n=2\); the exceptional
   first value therefore forces \(x=0\) since \(a_2\ne0\).
   Then \(R_{i,j+1}=b(1-a_{j+1}t)\) can be polynomial only
   if \(b=0\), contradicting the anchor at that exceptional
   first value. Thus \(z=1\), giving a polynomial of degree
   \(l+1\). Comparing the highest powers in the cleared
   recurrence gives \(1+\mu x=0\). This makes the first
   three clocks equal, impossible.

3. **Unit first diagonal, resonance.** Here \(s_1,\ldots,s_m\)
   vanish, \(s_{m+1}=1\) after normalization. For \(m=3,4\)
   use \(p_{m-1},p_m\) as in the zero-diagonal case: both are
   positive clock powers of \(p_1\), and \(Dp_m=0\).
   For \(m=1,2\) the criterion \(\Delta=0\) gives respectively
   \(-48(t+2)^2=0\) or \(2(t+3)^2=0\).

   For clarity here is the entire remaining two-row elimination.
   In the two cases \(m=1,2\), respectively, the first rows
   \(s\) and corrections \(w\) are
   \[
   \begin{array}{c|c|c}
    m & (s_1,\ldots,s_5)& (w_1,\ldots,w_4)\\ \hline
    1&(0,1,-6,24,-80)&(1,-4,12,-32)\\
    2&(0,0,1,-12,90)&(0,1,-9,54).
   \end{array}
   \]
   Look at row two, of clock \(x\) and \(u\)-entry \(b\).
   Set \(R=(p_m)_2\) and \(P_j=(p_j)_2\) for \(j\ge m\).
   Then \(P_m=R,\ P_{j+1}=xP_j+bw_j\).
   In the second case \(R=0\): \(p_1\) must first start at
   a zero clock since \(Dp_1=a_2p_2,\ Xp_1=p_2,\ Dp_2=0\).

   When \(R=0,\ b\ne0\), divide the new row by \(b\).
   The equations on \(P_{m+1},P_{m+2}\) determine the two
   tap coefficients on row one and the current row unless
   \(x=t\); the next equation reduces respectively to
   \((x+2)^3/20=0\) or \((x+3)^3/30=0\).
   Hence \(x=t\) in either case. Then the two rows are
   proportional: for \(m=2\) the possible extra entry
   \((p_1)_2\) vanishes since \(t\ne0\). If also \(b=0\)
   when \(R=0\), only \(m=2\) could avoid a zero row, by having
   \((p_1)_2\ne0\) and \(x=0\). But the anchor
   \(p_1\equiv XPv\pmod{\mathbb F u}\) gives zero there.

   Finally if \(R\ne0\), the current diagonal is zero since
   \(Dp_m=0\) and earlier entries of \(p_m\) vanish.
   For \(m=1\) a zero clock would require \(b\ne0\) by the
   anchor, but the first two equations below give \(b=0\)
   at \(x=0\); for \(m=2\) the first zero was already used.
   With \(z\) the remaining tap on row one, the equations are
   \[
     z s_j=a_{j+1}P_{j+1}\quad(m+1\le j\le4),\qquad
     z s_5=a_6 xP_5+(1-a_6 t)s_5 b .
   \]
   The first gives \(z\). The next two equations in \(R,b\)
   have determinant, up to sign,
   \(6x^2(x+2)/5\) or \(3x^2(x+3)\), respectively. Hence
   \(x=t\). The second equation at \(x=t\) reduces to
   \(2R=0\) or \(27R/5=0\), respectively, impossible.

The [exact replay](dirk-sixth-surplus.py) checks the interpolation
determinant and the small elimination identities. Only small
prime factors are divided out; the clock and primitive
identities use degrees at most six. This proves the claim.

**Counting.** Compared with the count using second threshold
seven, the new surplus adds one whenever one of
\(\lfloor p/2\rfloor,p-1-\lfloor p/2\rfloor\) is exactly six.
It gives word lower bounds \(15,18,19\) at \(p=12,13,14\)
respectively over every nonzero commutative unital ring by
passing to a maximal residue field. The rooted grade-six
surplus is not added again. At \(p\ge15\) both midpoint grades
are at least seven: gains \(1,1,1,2,1\) into grades three
through seven would already pay both cumulative bounds.
No additional stage is asserted there.
