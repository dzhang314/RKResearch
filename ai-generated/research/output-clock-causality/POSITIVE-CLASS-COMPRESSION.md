# Causal two-state compression of a positive-weight clock class

Suppose a real ordinary lower triangular RK method has order \(2r+1\) or \(2r+2\),
\(r\ge2\), and in the even case has the actual alignment
\(b^{\mathsf T}A=b^{\mathsf T}(I-C)\). Select any same-clock class of
original live positions whose weights are all positive. Suppose its
restriction of \(E_{r-1}\) is constant across the class, and that of
\(E_r\) is contained in \(\langle\mathbf1,f\rangle\) for a real
vector \(f\) on the class. For example, these conditions hold when
the class is pure-clean through grade \(r-1\) and first visible
pures on it have restriction of rank at most one.

One can reduce this class to at most three positive weighted
representatives, chosen among its original weighted physical sites,
by a causal same-clock similarity. It preserves ordinary order at least
\(p\), the numerical clocks and all diagonals; it need not preserve the
entire RK method. It may be applied to several disjoint classes, and
says nothing about deleting stage rows,
coefficient conditioning, or the same procedure on mixed-sign
classes.

## Actual two-row solve

Let \(\omega,\nu,\mu\) be the class's moments of \(1,f,f^2\), and
let \(t\) be the value of \(f\) at the latest original site \(k\).
Put \(E=\nu-t\omega\), \(V=\mu-2t\nu+t^2\omega\).
The constant case is weighted averaging at the latest site.
If \(E\ne0\), define
\[
 s=t+V/E,\qquad a=E^2/V,\qquad a'= \omega-a.
\]
Here \(V>0\) and \(a,a'>0\) by strict weighted variance. Replace the
latest original site \(j\) with \(f_j\ne t\) by row \(\alpha\),
and \(k\) by row \(\beta\), with entries only in this class:
\[
 \alpha_i=\frac{b_i(f_i-t)}{a(s-t)},\qquad
 \beta_i=\frac{b_i(s-f_i)}{a'(s-t)}.
\]
These are affine rows. The first is supported through \(j\)
and its \(j\)-entry is nonzero. The \(k\)-entry of the second is
\(b_k/a'\ne0\), and its support is through \(k\). Thus the
resulting \(T\), identity on the other rows, is genuinely lower
triangular and invertible. It fixes the all-ones vector and
commutes with the clock.

With the new weights \(a,a'\), the actual new \(f\)-read is
\(s,t\), respectively. For every old physical column \(w\) the
two identities
\[
 a\alpha_i+a'\beta_i=b_i,\qquad
 as\alpha_i+a't\beta_i=b_i f_i
\]
give output equality for \(Tw\), and for the product of \(Tw\)
with \(Tf\). The latter is exact for every \(w\), not just
an assumed scalar model of a high root factor. It extends
linearly to every first factor whose class reads lie in
\(\langle\mathbf1,f\rangle\).

If \(E=0\) and \(f\) is nonconstant, let the suffix consist of
every trailing occurrence of the mean \(t=\nu/\omega\) in the
physical class order. Its arbitrary length is harmless:
concentrate it to one positive point at its last site. The
remaining prefix is nonempty, has the same weighted mean,
is nonconstant, and its last \(f\)-read differs from that mean.
Apply the \(E\ne0\) two-row construction to this earlier prefix.
The two groups have disjoint supports, so all three rows are
causal and both exact identities hold after summing the groups.

There is a sharp obstruction to two representatives for these
strong row identities when the last site's \(f\) equals the mean
and the variance is positive. Any causal invertible solution
conserving the original weighted row has its last weighted
representative at that original last site. The identity for
\(b_i f_i\) in that last column then forces its new \(f\)-read
to equal the old one there. The weighted first moment would
force the other read to equal the mean too, violating the
required positive variance. This does not rule out a different
order-preserving change using weaker identities.

## Graded order proof

Put \(A'=TAT^{-1}\) and \(b'^{\mathsf T}=b^{\mathsf T}T^{-1}\).
The new weights are the actual two or three claimed above, and
when assumed the alignment is preserved. Degree labels are the
true rooted grades; all unchanged or selected classes use their
actual old reads.

Through grade \(2r-1\), an actual root product has at most one
factor of grade at least \(r\). Every other factor is constant
on the corresponding averaging group, so the product commutes
with \(T\). Induction and primitive conjugacy therefore carry
each actual rooted profile in this range.

At grade \(2r\) each root factor still has an actual \(T\)-read,
and the only new discrepancy comes from two grade-\(r\) factors.
The weighted two-row identity gives zero error separately in
each altered group, so \(b'\) and \(b'^{\mathsf T}C\) both kill
the grade-\(2r\) discrepancy.

In the even case the only further grade is \(2r+1\).
A single root factor of that grade can advance the preceding
discrepancy once, and its weighted read remains unchanged by
\(b'^{\mathsf T}A'=b'^{\mathsf T}(I-C)\). Any nonunary root of
that grade still uses exact \(T\)-transformed factors: its
only possible changed products have grades \(r,r\) and an
additional grade-one factor, or \(r,r+1\). The grade-one read
is constant on the averaging group; in the other case the
first factor is in \(\langle\mathbf1,f\rangle\) and the second
is unrestricted. The same weighted identity therefore pays
both products in full. No word-only or approximate condition
is substituted for any actual rooted equation.

In particular for ordinary order five every positive same-clock
class already has the stated restriction ranks at \(r=2\):
\(E_1\) is constant there, and \(E_2\) adds only the local read
of \(A C\mathbf1\) beyond the constant scalar powers. The
corollary is about nonzero physical output weights, not stage
width or an order-improving construction.

**Read-only sanity, not the proof.** An exact rational Euler
extrapolation of order five on chain sizes \(2,3,4,5,6\) has a
positive clock-\(1/2\) class compressed from three weighted sites
to two. In a second order-five check, chains of lengths \(2,6\)
have aggregate weights \(2,18\) and four trailing chains of length
\(4\) have weight \(1\) each; the five remaining weights on chain
lengths \(1,3,5,7,9\) are the unique ones giving the usual degree-zero
through degree-four extrapolation moments in \(1/m\). Put all four
length-four blocks last. Their clock-\(1/2\) values are exactly the
class mean, and that class compresses from six positive weighted
sites to three. The 20- and 49-stage tableaux both matched all
17 rooted order-five conditions before and after compression.
A separate finite Fraction sanity checked the affine and weighted
row identities in 3,268 cases, including seven trailing means.
These are not numerical storage or precision tests.
