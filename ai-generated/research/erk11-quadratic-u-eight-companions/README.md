# Clean-only adjoint companions at the row-eight penultimate clean

**Result.** In the maximal all-live rank-two nonhalf \(N=10\)
quadratic chart with seven distinct active clean clocks and
\(u,v\) at physical rows 8,11, there are two new exact
f-free width conditions. They exclude the exceptional
earliest denominator \(E=0\) and the entire \(t=3/4\) slice
over the reals. They do not exclude the generic width.
Here “f-free” means no assumption about the specific forward
grade-five residual, not an assumed order of an adjoint method.
By the [eleventh-row law](../erk11-nonhalf-eleventh-endpoint-law/README.md),
the last early clean satisfies \(v=c_{12}=1-ty\).
The 17–18 real stage interval is unchanged.

## 1. An exact clean-only row obtained from an actual cut

Write \(Y=1-X\), \(\theta=1-y\),
\(K=Y(Y-y)=(X-\theta)(X-1)\), and \(Q\) for the
nonhalf carrier profile. Let \(R_1,R_2\) be the exact
grade-six weighted prefix rows with
\(W_1=K^2,\ W_2=K(ty-(2t-1)Y)\). As in the
[consecutive-clean cut](../erk11-quadratic-consecutive-clean-slope/README.md),
the exact row \(R_\dagger=2R_1+yR_2\) is supported
slotwise on the first ten, with weight
\(W_\dagger=K(Y-ty)(2Y-y)\).

Take the slotwise representatives \(R_i=b[W_i(C)+\delta S_i(C)]\)
with \(\deg S_i\le2\) from the eleventh-row proof. Thus the
literal vector \(L=R_\dagger/b\) is of grade four and has
model \(W_\dagger\). For the grade-four selector \(UK(C)\),
the physical weighted row \(R_*=b\,UK(C)\) has scalar
weight \(QK=2(t-2)W_1-yW_2\) and is supported on the first
eleven. Equality of the exact grade-six reads, and full
numerical rank on those coordinates, give the literal
identity \(R_\dagger=2(t-1)R_1-R_*\).
On all carriers, \(R_*=0\) and \(R_1/b\) is a live
common multiple of the four-late-carrier hull. Hence the
carrier polynomial of \(L\) is a live multiple of the same
hull. Call it \(H_{\rm late}\) after monic normalization.

Since \(A^*\) is strictly backward and \(L\) is zero at
every row after 10, the carrier trace of \(A^*L\) vanishes
at the four late carriers and at physical row 10
(which is a carrier in this chart). Its degree is at most
five: transpose the four tests \(\delta C^j\), \(0\le j\le3\),
with \(L\), of costs \(4+(3+j)\le10\), then use the same
carrier barycentric leading-coefficient step as earlier.
Therefore its carrier trace is \(H_{\rm late}\) times
a possibly zero affine polynomial. There is an affine
\(\ell\) with
\[
              h=A^*L-\ell(C)L
\]
zero at **all** carriers. Its row-10 coordinate is zero
even as a full physical row: \(A^*L=0\) there and \(L\)
has a live carrier value, forcing \(\ell(c_{10})=0\).
Both vectors are zero after 10. Thus \(h\) is actually
supported among the four early clean rows \(0,r,s,u\).
If \(\ell=0\) this reasoning still applies. If it is
nonzero, its linear coefficient is live by the row-10 zero,
but no such coefficient is divided out below.

Set \(J_d=\mathcal J W_\dagger\) and \(J'=J_d-\ell W_\dagger\).
Here \(\mathcal J P(X)=\int_X^1 P\), and
\(\mathcal I P(X)=\int_0^X P\).
For **every** actual grade-five vector of scalar model \(P\),
the pairing with \(h\) is \(\int_0^1 J'P\):
the first term uses one paid forward primitive after
transposition (cost \(6+4\)), and the affine-multiplied
literal \(L\) uses cost at most \(5+5\).
This is an exact weighted row identity, not a claim
that \(h\) itself is an \(E_5\) stage vector.

## 2. Constructing the affine correction without physical carrier clocks

Use the distinct effective nine nodes: seven physical clean
clocks and two virtual roots of \(Q\), all with live weights.
The ordinary two-charge row
\[
 m_j=\int_0^1 Q X(X-r)K(X-v)X^j,\quad 0\le j\le3
\]
selects exactly \(s,u\), with both charges live.
Thus \(D=m_0m_2-m_1^2\ne0\) and the unordered pair has
known polynomial \(X^2-\sigma X+\tau\) from its two Hankel
ratios. This fixes the full finite hull \(F_9\) and its
Lagrange weight numerator \(\mathcal K\), with
\(b_x=\mathcal K(x)/F_9'(x)\) at the effective sites
(after monic normalization if needed).

The residual \(g_d=A^*L-J_d(C)\) annihilates \(E_5\).
Its carrier trace has degree at most five as above.
In the effective coordinates its weighted six scalar
moments vanish, so its barycentric numerator \(G_d\)
has degree at most two. The actual three values at
\(v,\theta,1\) are \(-J_d(v),-J_d(\theta),0\), because
\(A^*L\) vanishes after 9.
The exact primitive factor gives
\[
 J_d=-\tfrac12 J_1-\tfrac12(X-v)W_1,\qquad J_1=\mathcal J W_1 .
\]
Thus \(g_d(\theta)=y^5/60\ne0\) and
\(g_d(v)/g_d(\theta)=t^3(6t^2-15t+10)\).
This calibrates \(G_d\) by interpolation at those
three distinct clocks **without dividing by \(4t-3\)**.
On the carrier trace, reduction modulo \(Q\) of \(L\)
is \(W_\dagger\). Consequently the affine correction is
\[
 \ell\equiv
       (\mathcal K J_d+G_d)/(\mathcal K W_\dagger)
                                      \pmod Q.
\]
Both factors in the denominator are invertible in the
quadratic quotient: \(\mathcal K\) by the live effective
weights, and \(W_\dagger\equiv2(t-1)W_1\pmod Q\) by
the noncontact and \(t\ne1\) guards.
The degree-two multiplication matrix makes the reduced
rational functions regular whenever these actual guards hold.
In particular no incidental Euclidean pivot is added.

## 3. Two paid companion equations

Let \(V_3=UK(C)(C-v)\) (grade five),
\(h_3=A^*V_3\) and \(h_b=A^*h\).
Since the respective actual inputs are supported no later
than \(u\), both adjoints are zero at and after \(u\);
their clean supports lie among \(0,r,s\).
They have carrier trace degrees at most six.
For \(h_3\) use \(5+(3+j)\), \(j=0,1,2\), against
the pure \(A(\delta C^j)\). For \(h_b\) apply the exact
grade-five weighted-row identity for \(h\) to the same
pure vectors of grade at most five. Because \(u\) is
physical row 8, six distinct carriers follow it (rows 9,10
and the four late carriers). The remaining carrier direction
is therefore at most one-dimensional for both vectors.
They have paid scalar reads through test grade four,
of models \(J_3=\mathcal J[(X-v)QK]\) and
\(J_b=\mathcal J J'\). The latter is obtained by applying
the grade-five weighted read for \(h\) to \(A\) of
the test; it is not a reverse order claim.

Let \(H=X(X-r)\), \(H_3=H(X-s)\).
Pair the two companions with \(H_3\) and \(XH_3\).
The clean coordinates all vanish with those tests, and
the carrier direction is common, so
\[
 G=\left(\int J_3H_3\right)\left(\int J_b XH_3\right)
    -\left(\int J_3XH_3\right)\left(\int J_b H_3\right)=0.
\]
Now pair with the literal grade-four selector \(U H(C)\).
Its only clean coordinate that can contribute is \(s\).
There both adjoints use just the incoming adjoint
contribution of the same physical edge from \(s\) to \(u\),
with factors \(V_3(u)\) or \(h(u)\).
The isolated ordinary charge
\(M_u=\int (X-v)QK H_3=b_u V_3(u)H_3(u)\) is live,
and \(M'_u=\int J'H_3=b_u h(u)H_3(u)\).
Cross-multiplication gives the second exact condition
\[
 L_*=M_u\int J_b QH-M'_u\int J_3 QH=0
\]
without assuming either the edge or \(h(u)\) nonzero.
Every application uses a test of grade at most four.

## 4. Two exact special exclusions

Reduce \(G,L_*\) to affine remainders in the ordered root
\(s\) of \(s^2-\sigma s+\tau=0\).
Any common finite \(s\) forces both quadratic norms and the
two-by-two coefficient cross to vanish. No slope is divided
by in those necessities; identically zero remainders are retained.

If the earliest denominator \(E=6r^2-16r+12-6y^2\)
vanishes, the prior border gives \(r=y=3/4\). The two exact
norm numerators and the cross then have degrees 30, 24, 23
in \(t\), with gcd 1. This excludes the entire width stratum.

Otherwise set \(t=N/E\) and use the nonzero scalar scaling
\(E/y\) of \(Q\), as in the prior packets.
After the known factor \(y^6\) is removed, the generic
bivariate numerator degrees are \((80,76),(64,60),(62,58)\).
For \(t=3/4\) impose \(4N-3E=0\) against each of the three.
The exact padded projections in each direction have degrees
218, 172 and 167. Their gcds are
\[
 (r-3/4)^{23}(r^2-8r/3+2)^{14},\qquad
 (y-3/4)^{23}y^{28}.
\]
The \(r\) quadratic is strictly positive. The remaining
\(r=3/4\) specialized common gcd in \(y\) is \(y-3/4\),
contradicting \(E\ne0\). This excludes \(t=3/4\) without
requiring a nonzero ordinary backward residual.
The two generic bivariate conditions remain for later work.

Run `python replay.py` with Python FLINT 0.9.0 and assertions
active. Stock Lean verifies the cleared scalar cofactor and
primitive-factor cores, not the physical rooted flags or
the bivariate resultants.
