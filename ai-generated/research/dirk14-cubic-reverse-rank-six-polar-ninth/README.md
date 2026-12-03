# A singular ninth old row that preserves the actual rank six

This is a second, genuinely different **nine-row prefix** for
the fixed
[cubic-reverse old emitter](../dirk14-order-six-cubic-reverse-rank-four-old/README.md).
The new clock is \(14/15\), with self \(-1/15\), and has
a genuinely live size-four defect. Unlike the
[dirty row at one half](../dirk14-cubic-reverse-rank-four-dirty-ninth/README.md),
this row preserves the original \(F_7\) rank **six** while
raising the actual \(P_5+F_6\) detector rank to nine.
The literal zero-output row remains an available and
nonzero tapped donor. No later row or scalar attachment
is claimed.

## Exact choice of the singular degree of freedom

Use \(C,h,P,U\) from the earlier old bank and put
\(Q=C(1-C)P(C)\), with \(J\) the primitive from zero.
On the first eight physical rows a basis for the actual
\(F_7\) is
\[
                    h,Ch,C^2h,C^3h,U,CU .
\]
Its support is precisely the six original proper seed
coordinates, including the zero-output row. The two
other rows are true pure evaluations at \(0,1\).

To prescribe a new defect projection at a clock \(e\),
let \(\Theta\) send this ordered basis to
\[
              m,e m,e^2m,e^3m,\delta,e\delta .
\]
Take \(e=14/15\), \(m=\mu P(e)\). The still free
\(\delta\) is the *actual original size-six* \(U\) defect
projection, not a new scalar polynomial clock.
The two scalar relations among the previous
\(P_5+F_6\) inputs are exactly \(Q,U\), as in the
[first-clean calculation](../dirk14-cubic-reverse-rank-four-first-clean-veto/README.md).
For the actual self \(d\) the two original compatibility
equations are
\[
  d\bigl(Q(e)-e(1-e)m/\mu\bigr)=JQ(e)-\Theta(JQ(C)),
  \qquad
  d\bigl(U(e)-\delta\bigr)=JU(e)-\Theta(JU(C)).
\]
The polynomial vectors \(JQ(C),JU(C)\) vanish at the two
pure coordinates and lie in \(F_7\). The exact identities
\[
\begin{aligned}
  JQ(T)&=-P(T)T^2(1-T)/12+(7/6-5T/4)U(T),\\
  JU(T)&=-P(T)T^2(1-T)/12+(1/6-T/4)U(T)
\end{aligned}
\]
make the first equation hold for every \(\delta\) at this
chosen \(e\), and the second hold with \(d=-1/15\).
The nonlinear product is also paid: the actual \(h^2\)
has basis representation \(\mu P(C)h\) on the first
eight rows, so \(\Theta(h^2)=m^2\). None of this
passes to an arbitrary regular self solve; the special
clock kills the first projection and the second self
factor is deliberately singular.

## Actual row and original rooted replay

Use the specific choice \(\delta=0\).
On each of the six scalar old inputs \(C^j\) and each
of the four original \(F_6\) inputs, prescribe the new
unary stage action by the true scalar primitive plus
\(\Theta\) of the earlier unary deviation, or just
\(\Theta\) of the earlier action on a deviation.
The two checked compatibility equations let the
actual eight-input square \(P_5,h,Ch\) determine all
earlier coefficients after the specified self.
The remaining two true input actions are replayed
as well. The actual old ghost-column tap lies in
\((-.018855,-.018854)\). All other row coefficients
are chronologically within the first eight and
the actual ninth self.

For the original rooted induction through size seven,
unary children use the just-paid input actions.
A single nonzero branch deviation, multiplied by
the scalar sibling powers, respects \(\Theta\): the
true old \(F_4,F_5,F_6\) are in \(hP_0,hP_1,hP_2+
\mathbb R U\) respectively, and the available leaf
pads lie in the displayed \(F_7\) basis. Two nonzero
branch deviations in this budget must both be the
first size-four direction, giving the paid \(h^2\)
product. Three such factors exceed size seven.
This proves exact coherence of the new coordinate
with the earlier **original** defect flags.

All 85 original rooted profiles on the actual nine
rows are independently replayed, with the size-six
and size-seven ranks \(4,6\), the exact \(P_5+F_6\)
rank nine, and the live \(h_9\) in \((.001663,.001664)\).
The gain of detector rank comes from the genuine
difference \(U(e)-\delta\ne0\), even though
\(Q(e)=e(1-e)m/\mu\) remains exact.
The prior 37 weighted order-six checks remain checks
of the original seed, not output conditions claimed
for this nine-row prefix.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
