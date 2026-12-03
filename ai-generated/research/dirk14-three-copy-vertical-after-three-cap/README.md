# The nonzero-pooled vertical return cannot wait past two exterior labels

Use the all-live normalized
[quadratic vertical flag](../dirk14-three-copy-forced-vertical-quadratic/README.md)
at one proper repeated pair. The first copy is
the first proper label, normalized to \(Y=1\).
Now allow **different** \(g\) heights at the two
copies, so \(\delta=g_{\rm second}-1/6\ne0\)
and their scalar pool is nonzero. This shows
that the second copy cannot first arrive after
three exterior proper labels. Longer waiting
is also impossible, since the fourth exterior
already has no separated row **before** any
return by the preceding collision factor.
This does not decide the genuine after-two
nonzero-pooled branch.

Before any return, the earlier genuine
exterior rows \(r,u,z\) have exactly the
same scalar/marked equations as the
[zero-pooled timing proof](../dirk14-three-copy-vertical-zero-pool-all-timing-cap/README.md).
In particular their live heights, affine \(P,Q\),
quadratic \(C,R\) and exact
\[
                     z=-ru(r+u)/(r^2-4ru+u^2)
\]
are those already forced there, including
its original sixth scalar polar. No weighted
pool of the as-yet uncreated physical second
copy is used in establishing those earlier rows.

Let \(F=Y(Y-r)(Y-u)(Y-z)\) be the numerical
exterior hull including zero, and let \(p\)
interpolate the actual \(h\) at those four
labels. Write \(\mathcal T\) for the linear
polynomial map multiplying \(h\) in the true
scalar reads, and
\(\mathcal S(f)=[Y^2]f+\frac32[Y^3]f+
\frac95[Y^4]f+2[Y^5]f\) for the scalar correction
multiplying \(g\). At a proposed second copy
with actual heights \(g=1/6+\delta,\ h=h_d\),
compare with the original first-copy row at
the very same clock.

* The original scalar input \((Y-1)F\)
  vanishes on all available physical donors
  of both rows. Their true difference therefore
  gives
  \(\delta\mathcal S((Y-1)F)
       +h_d\mathcal T((Y-1)F)(1)=0\).
* The actual marked input \(Yh-h\) agrees
  there with the scalar polynomial \((Y-1)p\):
  it vanishes at **both physical copies** of
  1 even if the new \(h_d\) is nonzero.
  Subtracting the two original same-clock
  marked outputs gives
  \[
     \delta \mathcal S((Y-1)p)
       +h_d\{\mathcal T((Y-1)p)(1)+Q(1)-R(1)\}=0 .
  \]
  This did not divide by the later height or
  its scalar pivot.

The exact determinant of these two undivided
equations, calculated from the earlier literal
taps, is
\[
 \frac{(r-1)(u-1)\,
   \{ru(r+u)+(r^2-4ru+u^2)\}^{3}}
 {10(r-2u)(2r-u)(r^2-4ru+u^2)(5r^2-14ru+5u^2)} .
\]
Its numerator is live: apart from the two
separations from 1, the brace is
\((r^2-4ru+u^2)(1-z)\). The denominator
guards were proved by the earlier actual
exterior rows, not by a generic height divide.
Thus both equations force \(\delta=h_d=0\)
and exclude the proposed nonzero-pool return.
Scalar poles in either test do not evade
the original determinant.

The earlier one-between, immediate, and
zero-pool exclusions are separate leaves.
In particular a return after two exterior
labels is different: the later \(h\)
there can change the actual \(C,R\) fits
before the third exterior is constructed.

## Replay

The replay recomputes the earlier scalar and
marked ratios exactly over \(\mathbb Q(r,u)\)
and verifies this original same-clock determinant.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
