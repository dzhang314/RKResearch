# Six exact reverse rows with a G pair and a separate S pair

This is a **local signed six-row fixture** in the restored off-old,
degree-five three-copy \(8+12\) fold. The actual quadratic defect
\(G=D_2\) is supported at one numerical clock, normalized to \(1\).
For \(S=AG\), there is also a genuinely split physical pair at a
different numerical clock. The \(G\) pool at \(1\) and the \(S\)
pool at the other pair each vanish. Neither pair has a zero
individual weight or zero scalar pool. This is not a scalar
quadrature attachment, a complete order-14 method, or an upper bound.

The [arbitrary-multiplicity rank theorem](../dirk14-three-copy-arbitrary-multiplicity-rank/README.md)
gives an actual four-dimensional \(W_8\) for a full twelve-new
order-14 completion. When \(G\) is supported just at \(1\) and a
numerical \(S\) pool is nonzero, \(S\perp BP_6\) gives at least
eight nonzero numerical \(S\) pools. Clock padding and the
successive ranks then give
\[
 W_{11}=\mathbb RG,\quad W_{10}=\mathbb RG+\mathbb RS,\quad
 W_9=\mathbb RG+SP_1,\quad W_8=\mathbb RG+SP_2 .
\]
Here \(B\) is the old three-clock hull and is nonzero at the
new clocks. In the proposed completion with just the two pairs
below, \(x\) is a singleton with nonzero \(S\), so the nonzero
pool premise would hold. The proof below checks the resulting
physical row identities as necessary local conditions, not
as a sufficient order theorem.

## Six literal rows and their measured profiles

Take either real root \(x\) of \(x^2-3x+1=0\), put \(y=x+1\),
and use reverse chronology
\[
 X=(0,1,x,1,y,y),\qquad w=(1,1,1,-1/2,1,-1/2).
\]
The two roots are separately isolated in \((19/50,39/100)\)
and \((261/100,263/100)\). In particular all four numerical
labels are different and every \(w_i\ne0\). The actual raw
reverse operator is \(A=\operatorname{diag}(w)\widehat
A\operatorname{diag}(w)^{-1}\). The lower triangular
\(\widehat A\) has the following rows:
- The first is zero and the second is \((1/2,1/2)\), with
  later entries zero.
- The third is the integrated-cardinal row on \(0,1,x\)
  through degree two, with total into \(1\) equal to
  \(x^3/[6(x-1)]\).
- For the first return to \(1\), solve numeric totals at
  \(0,1,x\) through degree two with targets
  \((1,1/2,1/3+1/3)\). Split the \(1\) total into the
  first copy and the current copy, whose self coefficient
  is \((x-1)/[2(x-2)]\).
- At the first \(y\) solve numeric totals at \(0,1,x,y\)
  with targets \((y,y^2/2,y^3/3,y^4/4+3s_y)\), where
  \(s_y=-5(3x-1)/36\). Split the \(1\) total so that the
  original \(A G\) row has normalized height \(s_y\).
  This split divides only by \(1/3-1/6\).
- The last row, returning to \(y\), is exactly
\[
 \left(
  \frac{x+1}{4},\ \frac{5(5x+1)}6,\ \frac{5(3x-1)}{12},\
  -\frac{5(11x-1)}{12},\ -\frac{x+1}{12},\ 0
 \right).
\]
  Its self coefficient is zero, and its physical tap into
  the first \(y\) is nonzero. It is not a duplicate row.

Define \(G\) by the actual degree-two scalar defect, and
\(S=AG\) by the actual product. The replay verifies
\[
 G/w=(0,1/6,0,1/3,0,0),\qquad
 S/w=(0,1/12,(5x-2)/36,(2x+5)/36,s_y,2s_y).
\]
In particular \(G_1+G_{1,\mathrm{return}}=0\) and
\(S_y+S_{y,\mathrm{return}}=0\). Both scalar pair pools
are \(1/2\); the \(S\) pool at \(1\) is
\((1-2x)/72\ne0\), and the singleton \(x\) has nonzero
\(S\). Both actual pairs give two independent feature rows:
\((w,G)\) distinguishes the \(1\) copies and \((w,S)\)
distinguishes the \(y\) copies. The \((G,S)\) minor on the
\(1\) copies is nonzero as well. The replay verifies the
six-column determinant of \([wP_3,G,S]\) and the
four-column rank of \([G,S,XS,X^2S]\).

## Original scalar and marked comparisons

The six-row checker verifies each original scalar
current and all four original marked actions:
\[
 \begin{aligned}
 A(wf)&=wJf+G K(f)+S\,L(f)(X),\quad f\in P_5,\\
 AG&=S,\qquad A(XG)=S,\\
 AS&=a_0G+S m_0(X),\qquad
 A(XS)=a_1G+S m_1(X).
 \end{aligned}
\]
Here \(Jf(X)=\int_0^X f(Y)\,dY\), \(K(f)\) is constant
and \(L(P_2)=0\). All coefficients are recovered from
actual rows. In particular
\[
 \begin{aligned}
 L(Y^3)&=3,\\
 L(Y^4)(X)&=\tfrac65(3X+2y),&
 L(Y^5)(X)&=6(X^2+2x),\\
 m_0(X)&=(-3X+4y)/6,&
 m_1(X)&=(-3X^2+3Xx+3X-x+1)/3 .
 \end{aligned}
\]
All 60 original physical components are compared, including
the nontrivial last row. At the **first** \(y\) the blind
quartic \(F=Y(Y-1)(Y-x)(Y-y)\) has \(JF(y)=L(F)(y)=0\).
Thus the height used above is not obtained by dividing by
that pivot. With an indeterminate height \(h\) in the
original cardinal solve and actual \(AG\) split, the true
\(AS\) residual is exactly
\[
                    (33-12x)(h-s_y)^2/5 .
\]
The multiplier is nonzero at both roots, giving the
required height also in the undivided scalar-pole case.

No later row, any remaining scalar moment, forward
restoration, or full rooted-tree condition is certified
in this packet.

## Exact replay

The verifier works in the two real embeddings of the same
quadratic field. Its cardinal denominators are the actual
distinct-label differences; the other divisions use the
explicit nonzero split or marked measurement pivots above.
It has no code dependency on the linked rank predecessor
(`5dceba63`).

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
