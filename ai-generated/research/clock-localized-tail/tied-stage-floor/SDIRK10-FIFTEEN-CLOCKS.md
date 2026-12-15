# Nowhere-zero strict SDIRK10 at width fifteen needs seven clocks

**Theorem.** Over the reals, an ordinary order-ten strict SDIRK
tableau of width fifteen with all quadratic stage defects nonzero
has at least seven distinct numerical abscissae. The substantive
exclusion is the exactly-five-clock case, without assuming signs,
clock ordering, or one fixed Gauss diagonal. Exactly six clocks
are impossible already by the complete intersection. The seven-or-more
clock cases and the central singleton remain open here; no change
to the unrestricted \(15\)–\(17\) interval is claimed.

## 1. The five-clock face is the fixed triple Gauss grid

Use the saturated [simple Legendre complete intersection](SIMPLE-LEGENDRE-COMPLETE-INTERSECTION-AND-WEIGHTS.md)
at \(p=10,m=5,n=6\). Its actual pairs \((c_i,g_i)\), with
\(g=A\mathbf c-\mathbf c^{\odot2}/2\), are distinct, since the
weighted polynomial evaluation space \(E_8\) is full. Their
equations of weights five and six have traces \(L_5,L_4\) and
vanishing first equation
\[
 U(c,g)=L_5(c)-g\,[A_3(c)+B_1(c)g],
 \qquad \deg A_3\le3,\quad \deg B_1\le1 .
\]
Here \(L_j\) is monic shifted Legendre. No numerical label can
carry more than three actual pairs: if \(U\) vanishes identically
there as a polynomial in \(g\), its trace \(L_5\) vanishes
there and the second equation has nonzero trace \(L_4\), with
degree in \(g\) at most three. Otherwise \(U\) allows at most two.
In particular, three amplitudes force this clock to be a root
of \(L_5,A_3,B_1\).

Even with signed weights, the scalar degree-nine quadrature
gives the positive definite \(5\times5\) moment Gram and hence
at least five effective pooled labels. At exactly five numerical
clocks their monic nodal polynomial is orthogonal to degree at
most four, so the clocks are the five Gauss roots of \(L_5\).
Fifteen pairs on these five labels force three pairs at every
label. In fact \(A_3=B_1=0\), from their five literal zeros.
No stage ordering has been changed.

For six labels, if \(B_1\ne0\) there can be at most one triple,
giving at most \(2\cdot6+1=13\) pairs. If \(B_1=0\) and
\(A_3\ne0\), its at most three roots carry at most three pairs
each, and every other label carries at most one: at most
\(3\cdot3+3=12\) pairs. If both coefficients are zero, there
are at most five labels.
Thus it suffices to disprove the fixed Gauss case.

## 2. Keep actual prefix and its primitive reads

Let \(\gamma\) be the common nonzero diagonal; row one has
\(c_1=\gamma\). Use normalized pairs \(X=c/\gamma-1\),
\(Z=2g/\gamma^2\), and \(N=A/\gamma-I\), which is strictly
lower triangular. The corresponding scalar operator is
\(\mathcal J f(X)=\int_{-1}^{X}f(t)\,dt-f(X)\).
For floor saturation \(F_j=GE_{j-2}\), with
\(G=\operatorname{diag}(\mathbf g)\); in particular
\(F_2=\operatorname{span}(Z)\),
\(E_2=\operatorname{span}(1,X,X^2,Z)\), and \(F_4=Z E_2\)
(as spaces, constant rescaling of \(G\) is immaterial).
The [first-three-row identities](FIRST-THREE-ROWS-AND-PHYSICAL-LEVEL-OBSTRUCTIONS.md)
give distinct clocks there and either a star \(c_2+c_3=4\gamma\)
or an arithmetic opening \(c_3=2c_2-\gamma\). On the Gauss
grid there is no star, and every arithmetic opening has
\(c_2=1/2,c_3=1-\gamma,\gamma\ne1/2\); the fixed-field check
below verifies these finite statements.

Write \(u=(c_2-\gamma)/\gamma\), \(k(X)=1+2X-X^2\),
\(h=k(u)\), and
\(r=2u(3u-2)/(-2+u+4u^2-u^3)\).
The first three normalized pairs are
\((0,1),(u,h),(2u,k(2u)+2ru)\),
with strict tap rows \(()\), \((u)\), and \((2u-r,r)\).
The same identities specify all four low primitive outputs:
\[
 \begin{aligned}
 N1&=X, & NX&=(Z-k(X))/2,\\
 NX^2&=((X-1)(Z-k(X))+X(Z/h-1))/3, &
 NZ&=XZ/h .
 \end{aligned}
\]
For example, \([A,CA-AC-A^2]\mathbf1=0\) gives
\(2NX^2=X NX+N^2X\), yielding the quadratic formula from the
other three.

At row four let \(f(X)\) be the quadratic interpolant of \(Z\)
at the old three distinct clocks, so \(\Delta=Z-f(X)\) vanishes
there. The Vandermonde on \(1,X,X^2\) has rank three, and
\(\Delta\) is the one missing \(E_2\) input before row four.
Thus \(N\Delta=0\) at row four by strict causality. It is a
linear equation in the unknown defect at each of the five
fixed clocks, and its slope is a unit at the chosen prime.
At an old clock the old pair already satisfies this equation
by those same exact causal zeros, so uniqueness would repeat
the entire pair. Repeating a numerical clock is allowed, but
repeating both coordinates is not: all polynomials in \(E_8\)
would agree on the two physical rows, contradicting that
\(E_8\) is full. At either new clock the solved defect is
nonzero and the leading four rows have \(E_2\)-rank four,
as certified below. The fourth strict row is determined
by its reads of \(1,X,X^2\) on the first three rows.

For a possible fifth row after such an actual fourth row,
the genuine grade-three inputs \(X^3,XZ\) have
\[
  NX^3=\mathcal J X^3+ ZQ,\qquad N(XZ)=ZR,\qquad Q,R\in E_2 .
\]
This is exactly \(F_4=Z E_2\), since \(XZ\) has zero scalar
model. The leading four rows of both outputs are already
determined. Their nonzero \(Z\)'s and full \(E_2\) rank
determine the coefficients of \(Q,R\) uniquely. On a proposed
clock \(X=t\) and an unknown defect \(Z=z\) at row five, its
four strict taps are uniquely linear functions of \(z\):
solve their \(E_2\) reads using the already inverted rank-four
prefix. The two genuine grade-three outputs then impose two
polynomials of degree at most two in \(z\).

## 3. The fixed-field check rules out row five

Work in the real splitting field of the five Gauss nodes.
At the prime 313 their monic polynomial has five simple
reductions, the five distinct labels
\(46,84,157,230,268\) in \(\mathbb F_{313}\); compute from
\(63(2c-1)^5-70(2c-1)^3+15(2c-1)\).
At any prime of the splitting field above 313, reduction
is injective on the five Gauss clocks. The replay checks every
distinct reduced opening triple. The exact roots \(1/2\) and
\(1-\gamma\) give the certified arithmetic residues, so
injectivity identifies the two actual clocks as those roots.
No assumption on numerical order or choice of one embedding
is needed.

For every allowed \(\gamma\) and allowed row-four label the
replay checks the normalized denominators and slope. For the
two new fourth clocks per \(\gamma\) it checks nonzero defect,
the actual four-row \(E_2\) determinant, and all fifth clock
choices. Both polynomials in the hypothetical fifth defect
retain degree two on reduction. At each old clock the exact
old defect is already a shared root: the fifth row with that
pair would give the old row's low reads by the old strict
tap row padded with zeros, and uniqueness of the \(E_2\)
solve then gives the same two higher outputs. Divide out
this exact factor from both quadratics; the two remaining
linears have nonzero determinant modulo 313. Thus there
is no fifth root other than the forbidden exact old pair.
At the fifth unused clock the two quadratics instead have
nonzero Sylvester determinant modulo 313, so no common
root exists at all.

Every reduced quantity used for coefficients lies in the
fixed Gauss splitting field and is integral at the selected
prime after only the tested unit inversions. The nonzero
determinants lift to characteristic zero, and coprimality
holds over any extension of that coefficient field.
No unknown real fifth defect is reduced or assumed integral.

Exact replay: run `python3 -B check-sdirk10-fifteen-clocks.py` in this directory.
All arithmetic is modular integer arithmetic at one split
prime; there is no numerical search or Lean certificate.
