# Rank-two fifth-grade reflected traces and the small seed band at width 24

Let \(K\) be any coefficient field. All spaces and rows refer to one
strictly explicit width-24 ordinary order-sixteen tableau. Write
\(E_j,F_j\) for its numerical and pure rooted spaces at grade \(j\)
(rooted size minus one), \(c=A\mathbf 1\), \(C=\operatorname{diag}(c)\),
\(N=A^T\), \(y=1-c\), and \(o,t\) for the original first and last
physical rows. Assume
\[
\begin{gathered}
 b_t\ne0,\quad c_t=1,\quad
 d_t=0,\qquad d\coloneqq 2N(y\odot b)-y^2\odot b,\\
 S\coloneqq\{y_i:d_i\ne0\},\quad |S|\ge8,\qquad
 E_8^\perp=d\,K[X]_{\le5}(y),\\
 \dim F_5\ge5,\qquad \dim F_8=9.
\end{gathered}                                                   \tag{1}
\]
The equality is the **full** original annihilator, not a
terminal-deleted one. There is no rank hypothesis on \(F_7\) beyond
paid strict growth.

Under (1), the fifth-grade reflected fit space has rank one or two,
the actual blind carrier has dimension at least three, and
\(\dim F_5=5\). If \(|S|\le14\), fit rank two is impossible over
every coefficient field. In characteristic zero this small seed
band is impossible altogether: rank one yields a fixed seven-root
Jacobi calculation with all **168** stopped evaluations nonzero.
The characteristic-zero conclusion includes real coefficients and
does not need an order on the original field. This is a written
scoped reduction and an exact replay, not a native Lean exclusion,
an unrestricted \(F_7\) exclusion, or a new stage-count floor.

## 1. Genuine traces and the blind carrier

Put \(T=\{i:d_i\ne0\}\) and \(m=|T|\). The numerical seed sites
in \(S\) are not counted as physical rows. Define
\[
 G\coloneqq\{i\notin\{o,t\}:d_i=0,\ y_i b_i=0\},\qquad
 \mathcal H\coloneqq\{f:\operatorname{supp}f\subseteq G\cup\{t\},\
                   b^T f=0\},\qquad h=\dim\mathcal H .
\]
Restriction to \(G\) is an isomorphism on \(\mathcal H\): the
remaining terminal value is uniquely fixed by \(b_t\ne0\).
Thus \(h=|G|\), and \(\mathcal H\) is \(C\)-invariant because
\(y_i b_i=0\) everywhere on its support and \(c_t=1\).

For \(f\in F_5\) the original trace derivation in §3 of the
[paid physical ingress](../erk16-paid-physical-weak-ingress/README.md)
gives unique \(Q_f\in K[X]_{\le5}\), \(P_f\in K[X]_{\le4}\) with
\[
               d_i f_i=Q_f(y_i)d_i,\qquad
             y_i b_i f_i=P_f(y_i)d_i.                          \tag{2}
\]
Uniqueness follows by weighted interpolation on the \(|S|\ge8\)
occupied seed labels, so \(f\mapsto(Q_f,P_f)\) is linear.
If \(Q_f=0\), then \(f_i=0\) wherever \(d_i\ne0\); at a
zero-seed row the second trace is zero directly. Also \(f_o=0\)
by strictness and \(b^Tf=0\) by pure exactness. Thus \(f\in\mathcal H\).
Conversely, both traces of any \(f\in F_5\cap\mathcal H\)
vanish, including at \(t\) by \(d_t=0\) and \(y_t=0\).
The common kernel is \(F_5\cap\mathcal H\), and the projection
to \(Q_f\) is injective on pairs. Set
\[
 r\coloneqq\dim\{Q_f:f\in F_5\},\qquad f_j\coloneqq\dim F_j,
 \qquad r+\dim(F_5\cap\mathcal H)=f_5.                          \tag{3}
\]

A nonzero pair cannot have both \(\deg Q_f\le3\) and
\(\deg P_f\le2\). Its original contrast
\[
                     V\coloneqq yb\,Q_f(y)-dP_f(y)              \tag{4}
\]
has two different reflected clocks by the paid contrast test.
The physically latest nonzero \(V\) row and latest different-clock
row give three and two genuine primitive reads, respectively;
the masked read includes all later repeats. The largest multiplier
degree in either read is two. The two port costs are therefore
at most \(8+3+2+3=16\) and \(8+2+2+4=16\). The paid cubic
gate in §4 of the ingress forces \(Q_f=0\), a contradiction.
No positivity is used here.

## 2. Original carrier admission and early visibility

Every seed coordinate of \(f\in\mathcal H\) is zero, including
the separately guarded terminal coordinate. The full band in
(1) gives \(f\in E_8\) by double annihilator duality. The actual
probes \(b^TC^kf\) all equal \(b^Tf=0\): on this support a
nonzero \(b_i\) requires \(c_i=1\). Also \(f_o=0\). In the
actual scalar-plus-pure decomposition of \(E_8\), the polynomial
representative \(L\) of \(f\) therefore has \(L(0)=0\).
Its first eight probes kill \(L/X\) by the \(8\times8\)
\(X\)-weighted Cauchy matrix \(1/(i+j+2)\), \(0\le i,j\le7\).
The largest scalar probe cost is \(8+7+1=16\); all Cauchy
denominators and Vandermonde differences are paid. Hence \(L=0\)
and \(\mathcal H\subseteq F_8\). This uses zero, not merely
constant, probes and needs no order seventeen.

The seed has at least fifteen physical rows: for \(|S|\ge15\)
this is direct. If \(|S|\le14\), every seed site is isolated by
its actual Lagrange polynomial of degree \(|S|-1\). The signed
seed moment is zero at cost \(|S|+2\le16\), so each fibre has at
least two original seed rows. In this case \(m\ge2|S|\ge16\).
The terminal, seed and blind rows are disjoint, giving
\(h+m+1\le24\), hence \(h\le8\).

If \(F_{j+1}\subseteq\mathcal H\) for \(j=5\) or \(6\), apply
the paid **incoming** Hermite gain from \(F_j\) into
\(\mathcal H\) using the true \(A,C\) and the generator
\(\mathbf 1\). At least seven nonzero \(c\)-labels on \(T\)
fail to represent \(\mathbf 1\) there, since all carrier
values on \(T\) are zero and at most one of the eight or
more seed labels reflects to \(c=0\). The genuine primitives
through grade six are in the target, as is \(AF_j\).
Thus \(h\ge f_j+3\). In particular \(F_7\not\subseteq\mathcal H\)
since \(f_6\ge6\).

If \(F_6\subseteq\mathcal H\), the same cost gives
\(h\ge f_5+3\ge8\). At \(h=8\) one has \(F_8=\mathcal H+F_7\),
by actual membership of \(\mathcal H\) and the nonzero quotient read
on \(F_7\). This makes \(F_8\) clock-invariant, since
\(CF_7\subseteq F_8\). The paid incoming gain then charges four
dimensions at \(F_7\to F_8\), impossible for \(f_7\ge7,f_8=9\).
Thus \(F_6\not\subseteq\mathcal H\).

Suppose \(F_5\subseteq\mathcal H\). The genuine ordinary order
pays separation and strict pure growth through grade eight;
hence \(f_5\ge5,\ f_6\le7\). Outgoing Hermite at grade five
charges three if \(F_5\) is clock-invariant, so it is not.
A single increment would give \(F_5+CF_5=F_6\) by actual
clock advance, making \(F_6\) hidden. Thus the increment is two,
with \((f_5,f_6,f_7,f_8)=(5,7,8,9)\). The genuine
\(F_5+CF_5\) lies in \(F_6\cap\mathcal H\), so that intersection
has dimension six, since it is not all of \(F_6\).
For \(h=6\), \(\mathcal H\subseteq F_6\); its outgoing gain
charges three in \(F_7\), contradicting \(f_7=8\). For \(h=8\),
the preceding stable \(F_8\) contradiction applies.
For \(h=7\), \(F_7\) has quotient rank one modulo \(\mathcal H\):
it is nonzero by \(F_6\not\subseteq\mathcal H\), and rank two
would give the same contradiction \(F_8=\mathcal H+F_7\).
Then \(F_7=\mathcal H+F_6\) and is clock-invariant, contradicting
the incoming cost three at its lone \(F_6\to F_7\) increment.
Hence \(r>0\).

## 3. Rank two without a one-head assumption

**At least ten numerical seed sites.** Choose a nonzero
physical seed coordinate on each label in (2). For any two
pairs, \(Q_1P_2-Q_2P_1\) vanishes on all these labels. Its
degree is at most nine, so the polynomial is zero. Reduce one
nonzero pair to its coprime ratio pair \((U,W)\), \(U\ne0\).
Every pair has the form \((UH,WH)\) by cancellation and
coprimality; if all second polynomials are zero, use \(U=1,W=0\).
The space of these multipliers has dimension \(r\); its degree
cap \(l\) satisfies \(l+\deg U\le5\) and, if \(W\ne0\),
\(l+\deg W\le4\). If \(r\ge3\), kill the top two coefficients
on a nonzero multiplier. Its pair has degrees at most three
and two, contradicting the cubic exit. If \(r=2\), killing only
the top coefficient supplies a nonzero pair of degrees at
most four and three.

**At most fourteen numerical seed sites.** This alternative
overlaps the previous one. The same paid site isolation gives
\(\sum_{i:y_i=a}d_i=0\) at every \(a\in S\). Let
\[
 R\coloneqq\left\{a:\sum_{i:y_i=a}y_i b_i\ne0\right\}.
\]
These are actual signed nonzero pools, and their labels are
nonzero. There are at least eight: otherwise the monic hull
of \(R\) has degree at most seven, so its first eight
\(X\)-weighted moments kill it by the paid Cauchy matrix.
Pooled cancellation is allowed in this test.

Let \(B\) be the set of labels receiving at least one off-seed
physical contribution with \(y_i b_i\ne0\). Those rows are
disjoint from \(G,T,\{t\}\), giving \(|B|\le23-m-h\).
Thus \(k\coloneqq|R\setminus B|\ge m+h-15\). These labels lie
in \(S\). Every \(Q_f\) vanishes on them: at \(a\in R\setminus B\),
multiplying the pooled read by \(Q_f(a)\) and summing (2)
on the nonzero seed coordinates gives
\[
 Q_f(a)\sum_{i:y_i=a}y_i b_i
          =P_f(a)\sum_{i:y_i=a}d_i=0 .
\]
The space of \(Q\)'s is nonzero and contained in the
degree-five multiples of the monic hull \(J\) of these \(k\)
roots, so \(r\le6-k\). Hence \(r+m+h\le21\). Together with
\(m\ge16,\ r+h\ge f_5\ge5\) this gives
\[
                  m=16,\quad f_5=5,\quad h=5-r,\quad k=6-r .
\]
There are exactly eight seed labels, each with two physical
coordinates, and the \(Q\) image is exactly \(J K[X]_{\le r-1}\).

If \(r\ge3\), lift \(J,X^2J\) to their actual pairs. The second
polynomials then agree with the same multiplication by \(X^2\)
on the eight nonzero seed labels, by (2). Their resulting
difference has degree at most six, so the identity is literal.
The pair with \(J\) has degree at most three in its first
polynomial and at most two in its second, again impossible.
If \(r=2\), lift \(J,XJ\) the same way, giving a nonzero
pair of degrees at most four and three.

These ranges cover all \(|S|\ge8\). Thus \(1\le r\le2\) and
\(h\ge f_5-r\ge3\), without assuming a one-head forward flag.

## 4. Weak-four packet and the \(F_5\) upper bound

Any nonzero pair of degrees at most four and three has at
least four numerical contrast labels. Otherwise the hull of
at most three labels times the first eight monomials kills
its product with \(Q_f\) by the paid \(X\)-Cauchy test.
The two original costs are at most \(4+10+2=16\) and
\(3+10+3=16\). If there are exactly four numerical labels,
their degree-four hull \(Z\) yields the seven actual
global moments of \(XQ_fZ\) by the same moment law.
At the physically latest active contrast row, \(a\ne0\)
and \(Q_f(a)\ne0\), and the true reverse port with \(1,X\)
pays the two unmasked stops. At the latest row of a different
clock, \(X-a\) kills every later repeat; the third stop is
also paid. The port costs are at most \(8+4+1+3=16\)
and \(8+3+1+4=16\). The
[low-degree](../erk16-paid-low-degree-weak-ports/README.md)
or [quartic second-stop](../erk16-paid-weak-four-quartic-second-stop/README.md)
exit rules out this packet in every paid field.

If \(f_5=6,r=2\), then \(h\ge4,\ m\ge15\).
Since nonzero contrast is disjoint from the blind, seed
and terminal rows, at most four physical contrast rows remain.
The nonzero degree-four/three trace just supplied is therefore
weak-four. If \(f_5=6,r=1\), the degree-five/four trace has at
least three contrast labels: at most two would give the same
eight \(X\)-weighted tests on a nodal product of degree at
most seven, now with multipliers of degree at most nine
and costs \(5+9+2=16,\ 4+9+3=16\).
Since \(h\ge5,\ m\ge15\), those three physical rows exhaust the
budget, giving \(h=5=\dim(F_5\cap\mathcal H)\).
Therefore \(\mathcal H\subseteq F_5\), and the outgoing gain
of three demands \(f_6\ge8\), impossible. Strict growth gives
\(f_5\le6\) already. Hence \(f_5=5\), without the literal double jump.

In the small-seed range with \(r=2\), the proven \(m=16,h=3\)
again leaves at most four actual contrast rows. The same
weak-four packet excludes this case.

## 5. Small seed band with rank one: Jacobi in characteristic zero

Here \(r=1,m=16,h=4,k=5\) by §3. At most three off-seed rows
have nonzero \(yb_i\). Since \(R\setminus B\) has five labels
and \(|R|\ge8\), all three rows are present, with distinct clocks
in \(R\), and \(|R|=8\). Thus the unique monic \(Q=J\) vanishes
exactly on their complementary five labels \(R\setminus B\).
At all three off-seed rows \(J(y_i)\ne0\), so these are the true
contrast rows. Equation (2) kills contrast at every seed row,
and on any other off-seed row \(yb\) is zero. The other numerical
seed labels in \(S\) are not identified with the pooled labels
in \(R\).

The sixteen seed rows, four blind rows, three contrast rows,
and terminal account for all twenty-four rows. The physical
origin is a seed or contrast row and has reflected clock \(1\).
In the contrast case its clock already lies in \(R\); in the
seed case its pure origin value zero in (2) gives \(J(1)=0\),
again \(1\in R\). Write the monic hull of \(R\) as
\((X-1)D_7(X)\). The original reflected moments give
\(\int_0^1 X(1-X)D_7(X)X^j=0\) for \(0\le j\le6\):
the highest scalar degree is \(1+8+6=15\).
The rational Gram in degrees zero to six is nonsingular
(positive definite over \(\mathbb R\)), so it is nonsingular
over any characteristic-zero field. Thus \(D_7\) is the monic
normalization of
\[
 11440X^7-40040X^6+56056X^5-40040X^4
                 +15400X^3-3080X^2+280X-8 .
\]
The seven defining moments are checked by the exact replay.

At the latest true nonzero contrast row, with clock \(a\)
outside the five roots of \(J\), the true port at multiplier
\(1\) gives \(\int_0^a XJ=0\). The two orders are
\(8+5+3=16\) and \(8+4+4=16\). There are \(56\cdot3=168\)
choices of the five roots and the remaining clock.
The replay isolates six Jacobi roots by disjoint rational
sign-change boxes, with the seventh root exactly \(1/2\).
These account for all seven roots by degree, and \(1\) is
a separate exact root. Exact interval propagation on
each monic product and its anchored primitive certifies
that every stopped evaluation is nonzero.

For a characteristic-zero field the eight labels generate
a finite algebraic extension of \(\mathbb Q\), which embeds
into \(\mathbb C\). All its candidate labels map to the
same eight real roots just certified. Monic normalization
has removed any nonalgebraic nonzero scalar of \(Q_f\);
the stopped equation for \(J\) lies in that finite extension
and persists under the embedding. It is therefore impossible
in the original field. This last root argument makes no
assertion in positive characteristic.

Run the standard-library replay and compare the expected output:

    python3 replay.py

The replay does not certify the structural hypotheses in (1).
