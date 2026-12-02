# Genuine first-two gate for three old pairs and eleven distinct scalar sites

This is a literal local restriction, not an existence
claim. Use an eight-row dense-five forward decoder
with its true endpoint rows, three genuine signed
old reverse pairs at distinct clocks \(0,u,1\) in
local units, and **eleven distinct scalar rows**,
including the two endpoints and the two real
old-clock matches. No scalar twin is used.
The physical reverse scale \(a\ne0\) maps local
\(Y\) to \(T=aY\), with primal \(X=1-T\).
Each old pair has equal reverse receiving profiles
and equal-opposite nonzero weights. Both scalar
endpoint columns, all negative old columns, and
the two final scalar old mates are silent on the
nonendpoint histories. The negative copies can
therefore fold into their equal-clock scalar mates
in the physical signed transpose, since each has
the exact attached \(I_XD_F\) row. The two scalar
endpoint folds use the literal first and last
forward rows. The accounting is
\(8+6+11-3-2=20\) actual rows when these literal
hypotheses hold; it does not require equal receiving
histories between an old copy and its scalar mate.

Here the earlier raw positive receiver at \(u\ne0,1\)
is Euler from old origin. The raw later old receiver
at \(1\) is honest for the literal quadratic word:
its tap at old \(u\) is \(1/(2u)\), with row sum
completed at origin. Assume each actual nonendpoint
scalar is honest through the original reverse words
of length three. This is a substantive low hypothesis;
it is not a statement about arbitrary 20-stage ERK.

## Actual two independent old directions

Write \(d=\mathcal L Y-Y^2/2\).
Its value on the actual old \(u\) pair is
\(-u^2/2\), and it is zero on old \(1\), at origin
and at the actual nonendpoints. Its true primitive
\(\mathcal L d\) is zero at old \(u\) and equals
\(-u/4\ne0\) at old \(1\); it is zero on all actual
scalar nonendpoints by cubic honesty.
Thus the two original nominal-zero words give two
independent pure old corrections on the complete
**readable** history. The scalar endpoint columns
are silent; their values need not obey either
profile. There is no use of a nominal vector
whose actual old values have not been checked.
The original scalar \(\mathcal Ld=0\) condition
also implies a zero tap on the earlier old \(u\)
column because the negative column is silent.
The origin remains available.

The original through-four scalar cofactor space
has at most two directions, represented by
\[
      H_4=\mathcal L^2 d,\qquad
      E_4=\mathcal LY^3-Y^4/4 .
\]
Indeed all actual through-three nominal-zero
inputs vanish on scalars and on the origin,
and their only readable old profiles are those
two old directions. Their true primitive can
supply only \(H_4\) on the scalars because
\(\mathcal Ld\) is scalar zero. A nominal input
through three adds the single new cubic-power
primitive \(E_4\); lower nominal powers already
have honest scalar primitives. Clock prefixes
of former nominal-zero inputs remain zero on
the scalars. This also justifies the dimension
claim without postulating a polynomial basis.

## Genuine first and second scalar rows

At the first nonzero scalar \(s\), the only
available nonzero-clock donor is old \(1\) after
the old-\(u\) tap vanishes. Its actual tap must
be \(s^2/2=s^3/3\) from the two honest pure
equations, so \(s=3/2\) (since \(s\ne0\)).
This is a **local** clock: \(T=3a/2\) can be
a genuine physical interior.
At that row \(H_4(s)=-us^2/8\ne0\), and
\(E_4(s)/H_4(s)=1/(2u)\).

At the next actual scalar \(t\), there are two
nonzero-clock readable sources, old \(1\) and \(s\),
with actual taps \(\alpha,\beta\). Honesty gives
\[
       \alpha+s\beta=t^2/2,\qquad
       \alpha+s^2\beta=t^3/3 .
\]
The determinant is \(s(s-1)\ne0\). The exact
solution is
\(\alpha=t^2(9-4t)/6\),
\(\beta=(2/9)t^2(2t-3)\).
The actual \(H_4(t)\) is \(-u\alpha/4\).
If the genuine scalar quartic span were rank one,
the rank-one relation from the actual first row
would force \(E_4(t)=H_4(t)/(2u)\), or
\((9/8)\alpha+s^3\beta=t^4/4\).
Its original undivided residual is
\[
         (9/8)\alpha+s^3\beta-t^4/4
                    =-t^2(2t-3)^2/16 .
\]
Since \(t\ne0\) and the actual scalar sites are
distinct (\(t\ne s\)), it cannot vanish.
No division by \(H_4(t)\), by a later coefficient,
or by an output mass is made. The true scalar
quartic span is therefore exactly two-dimensional
under the stated original cubic honesty.
No higher condition or full tableau is asserted.

~~~sh
set -o pipefail
python3 -B verify.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
Python 3 and SymPy. The exact check uses the actual
first two equations and the undivided rank-one residual.
