# Fixed seven-body exclusion for any two copies in a regular 12-site DIRK12 suffix

This only excludes the following construction, not general DIRK12
with eighteen stages. Work over \(S=\mathbb Z[1/12!]\). There are 12
distinct rational scalar sites \(0,1,C,h_1,h_2,h_3\), where
\[
 C=\{1/18,1/6,1/4,1/3,1/2,2/3,5/6\}.
\]
All clocks and their signed weights are paid (belong to \(S\)), and
the quadrature is exact through degree eleven. The construction has
two actual size-seven old copies at any distinct \(z,u\in C\), in the
first two forward suffix positions. Its actual old size-seven
polynomial error band is the full space
\(X(X-z)(X-u)P_{\le3}\). The new nine-row compressed old bank is one
positive example of precisely these old-copy requirements for
\(z=5/6,u=1/2\). The reverse order starts with terminal 1 and the
three proper heads, followed by five unmerged bodies and then the
two copies. The argument does not require any individual head or
body weight to be a unit, or even nonzero. It allows nonunit
head and body gaps, and only uses paid reverse entries which
survive as literal postmerge entries.

## Literal low actions and the one two-row cut

Write \(Y=1-X\), \(I(P)=\int_0^1P\), and \(B=\prod_{c\in C}(X-c)\).
For \(c\in C\), write \(B_c=B/(X-c)\), and
\(\nu_{c,j}=I(XB_cY^j)\). The offset \(\boldsymbol\Delta\) is zero
on the heads and has
\(\Delta_c=-\nu_{c,3}/(6cB_c(c))\) on the bodies. This is the unique
paid vector of moments \(\sum_c\Delta_c c^j=-I(X^jY^3)/6\) for
\(1\le j\le8\); the last equality uses \(I(XBY^3)=0\). Write
\(\mathbf W_j=\mathbf w\odot\mathbf y^j\),
\(\mathbf G=\mathbf W_3/6+\boldsymbol\Delta\).
The required triangular reverse transpose \(K\) has low actions
\[
 K\mathbf W_0=\mathbf W_1,\quad K\mathbf W_1=\mathbf W_2/2,\quad
 K\mathbf W_2=\mathbf W_3/2+\boldsymbol\Delta,\quad
 K\mathbf W_3=(\mathbf W_4+3\mathbf y\odot\boldsymbol\Delta)/2,\quad
 K\boldsymbol\Delta=\mathbf y\odot\boldsymbol\Delta/4.
\]
The two top pairings on the full old error band are
\(\langle\mathbf f,K\mathbf W_4\rangle=I(fY^5)/5\) and
\(\langle\mathbf f,K(\mathbf x\odot\mathbf G)\rangle=0\).
These are explicit architecture hypotheses, not conclusions for
an arbitrary order-twelve matrix.

Let \(a,b\) be the two earliest unmerged bodies, in either order.
The polynomial \(f=XB/((X-a)(X-b))\) is in the full old band:
it vanishes at 0 and all five other bodies, which include both
copies **whatever the choice of the two copies**. Its genuine
top pairings therefore depend only on the two chosen earliest
bodies and the heads. The head contributions of
\(K(\mathbf x\odot\boldsymbol\Delta)\) are zero by chronology.
The first two rows and their earlier columns correspond exactly
to unmerged forward suffix coordinates after transposition, so
these actual taps are paid even if formal copied-row taps might
cancel during redirect.

Take the diagonal reference \(y_c/4\) on supported body directions,
not an assumption on the entire reverse matrix. Since
\(\mathbf x\odot\mathbf G=(\mathbf W_3-\mathbf W_4)/6+
\mathbf x\odot\boldsymbol\Delta\), the desired change relative to
that reference in pairing \(K(\mathbf x\odot\boldsymbol\Delta)\)
with \(\mathbf f\) equals \(-I(fY^5)/120\). To check the constant,
substitute the demanded \(K\mathbf W_4\) and the paid
\(K\mathbf W_3\), and replace the signed \(\boldsymbol\Delta\) reads
by \(-I(fY^3\,\cdot)/6\). Every nonzero tested polynomial has
zero constant term and degree at most eight. For the scalar
quadrature reads the degree is at most eleven.

If an outside prime makes either \(\Delta_a\) or \(\Delta_b\) zero,
chronology and the actual low \(K\boldsymbol\Delta\) equation
force the change on \(\mathbf x\odot\boldsymbol\Delta\) to be zero
at both rows modulo that prime: on the first two bodies its
support is either empty or proportional to
\(\boldsymbol\Delta\). Hence a nonzero residue \(I(fY^5)\) is
impossible. The exact arithmetic covers 15 of 21 unordered
pairs in this way, at primes 13, 17, 23, or 29. It never divides
by the vanishing residue or by a bare tableau coefficient.

## Exact reciprocal sum for the remaining pairs

Let \(e_1,e_2,e_3\) be the elementary symmetric coefficients of
\(1-h_1,1-h_2,1-h_3\), and
\(H(Y)=Y^4-e_1Y^3+e_2Y^2-e_3Y\). Set
\(\boldsymbol\Xi=\mathbf w\odot H(\mathbf y)\). This is zero on
the heads. As above the first body has forced diagonal \(y_a/4\)
in \(\mathbb Q\), and after subtracting the reference at the next
body, its two body taps annihilate \((\Delta_a,\Delta_b)\).
Thus the change on \(\boldsymbol\Xi\) is \(\beta\) times the change
on \(\mathbf x\odot\boldsymbol\Delta\), with
\[
 \beta=(\Xi_b/\Delta_b-\Xi_a/\Delta_a)/(b-a).
\]
Products and the quotient above use actual distinct rational
clocks; there is no residue division here. The scalar cardinal
identity gives
\(\Xi_c=I(XB_cH(Y))/(cB_c(c))\), and
\(\nu_{c,4}/\nu_{c,3}=1-c\) by the signed nodal moment. Hence
\(\beta=6+e_2 F_2-e_3 F_1\), with
\[
 F_j=-\frac{6}{b-a}(\nu_{b,j}/\nu_{b,3}-\nu_{a,j}/\nu_{a,3}).
\]
The four low actions and the diagonal reference on
\(\boldsymbol\Xi\) give the required first top change
\(-I(fY^5)/20+e_2I(fY^3)/12-e_3I(fY^2)/4\). This equals \(\beta\)
times \(-I(fY^5)/120\), cancelling the constant term. With the
nonzero denominator in this exact body, the necessary gate is
\[
 \sum_i\frac1{1-h_i}=L=
 \frac{30I(fY^2)+F_1 I(fY^5)}{10I(fY^3)+F_2 I(fY^5)}.
\]
Both the polynomial and the divided difference are unchanged
by switching the first two bodies. Later order does not enter.

## Nonunit and unit reciprocal sectors

Put \(M_j=I(XBY^j)\). Here \(M_3=0\),
\(M_2=5/6158592\in S^\times\), and \(M_1/M_2=22\).
In any characteristic outside \(S\), there must be at least
two proper head labels outside the fixed pinned labels. With
at most one such label, one could multiply \(XBY\) by \(Y-y\)
(or use a dummy label) and by one more \(Y\); their scalar
moments would require \(M_2-yM_1=M_3-yM_2=0\), impossible.
Consequently at most one proper rational head can reduce to 1.
It follows by valuation of the reciprocal sum that at primes
outside \(S\) not dividing the denominator of \(L\), none does.
At any other outside prime exactly one head reduces to 1.

For the three unpaid \(L\) sectors choose denominating primes
13, 12841 and 71, respectively. The nine pinned residues are
distinct at these primes. The other two proper heads are
therefore distinct and not pinned. Let \(s,t\) be the sum and
product of their reverse times. Their degree-eleven nodal
moment forces \(s=22t\) and hence \(s\ne0\). Test the first
body row on \(P(Y)=Y(Y-y_h)(Y-y_k)\). This vector is zero on
all reverse predecessors and its own diagonal is \(y_c/4\),
since \(\Delta_c\ne0\) in the residue. Its cubic low equation
requires
\[
 w_c y_cP(y_c)/4+(3y_c/2-s)\Delta_c=0.
\]
There are eleven distinct scalar sites in the residue, with
the two terminal scores aggregated. The unique cardinal
weight at \(c\) gives
\(w_cP(y_c)=(\nu_{c,3}-s\nu_{c,2}+t\nu_{c,1})/(cB_c(c))\).
The displayed low equation is thus \(s\Delta_c\) times the
factor \((3/2)y_c(\nu_{c,2}-\nu_{c,1}/22)/\nu_{c,3}-1\).
For either possible first body in each of these sectors, all
guards hold and the factor is one of \(5/12,9/20,1/8,1/36\),
nonzero. The arithmetic certificate verifies this directly.

On the three paid \(L\) profiles all \(1-h_i\) must be units.
Let \(N(h)=M_2+(M_1-LM_2)(1-h)\). The head cardinal numerator
is \(N(h)\) times a unit (integrate against the two other head
factors and use \(M_3=0\)). Thus each weight forces
\(N(h)/\prod_{a\in\{0,1\}\cup C}(h-a)\in S\). At a pinned
\(a\) with \(N(a)\in S^\times\), this forces \(h-a\) to be a
unit. Each of the three sectors has two such pins a unit gap
apart. Their complete signed two-term \(S\)-unit equation
normalization is independently enumerated from the published
[complete von Känel–Matschke count](https://bmatschke.github.io/solving-classical-diophantine-equations/#data-for-s-unit-equations)
of 190 positive primitive unordered triples, giving 1137 signed
ratios. The resulting complete individual candidate counts are
219/211/183, and after actual pinned divisibility 14/14/12. The
only exact head triple is \((17/15,3/4,17/18)\) in the
\(L=29/2\) sector. Its unique terminal weight \(37361/2356200\)
is unpaid at 17. This closes all 21 pairs, including both
orders and all choices of the two later copied bodies.

Run `python3 -B fixed-seven-all-pairs.py` to replay every rational
calculation, finite-field guard and complete signed count.
This mathematical/arithmetic packet keeps the fixed seven-body
architecture scope; it does not exclude new body clocks, a
rank-three old top band, altered reverse head positions, or
other order-twelve constructions.
