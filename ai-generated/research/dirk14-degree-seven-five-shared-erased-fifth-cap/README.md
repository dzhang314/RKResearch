# The fifth-proper erased helper cannot pay the original third/fourth marked reads

This excludes ordinary order 14 in the literal
[usable-donor five-overlap fold](../dirk14-degree-seven-five-shared-usable-donor-lemma/README.md)
when the one erased new weight occurs at the **fifth
proper reverse row**. All three possible appended old
labels for that row and all chronological orders of
the four preceding live shared stages are included.
The actual erased residual is live by the usable-donor
proof, so the actual raw \(H=D_2\) is diffuse over the
five shares. The result does not cover the all-live
diffuse chart or imply any general stage-count bound.

## The true quintic at the erased helper

Normalize the proper starting clock to \(1\); write
\(1,t,u,v\) for the first four proper reverse clocks
and \(z\) for the erased fifth. They must be shared,
since the first off row needs four earlier usable
shared donors. The literal weighted scalar inputs to
the erased row have hull \(P_5=X(X-1)(X-t)(X-u)(X-v)\),
even with an arbitrary nonzero physical self at \(z\).
The true \(D_0,D_1\) are zero and the raw helper
quadratic \(H_z\) is live.

The weighted clock flag gives \(W_{11-i}=H P_i\) for
\(0\le i\le3\). Let \(k_3,k_4,k_5\) be the true
normalized cubic, quartic, and quintic ratios
\(D_j/H\), of degrees at most one, two, and three.
The actual first row calibrates \(3/2,9/5,2\).
The actual second causal hull \(P_3=X(X-1)(X-t)\)
and its \(X\)-multiple give the cubic and quartic
ratios at \(t\); the third causal hull
\(P_4=X(X-1)(X-t)(X-u)\) gives the quartic at \(u\).
Explicitly, with \(I_t,I_u,I_v\) the reciprocal
live quadratic heights in these clock units,
\[
\begin{aligned}
 k_3(t)&=1+t-\left(\int_0^tP_3\right) I_t,\\
 k_4(t)&=(1+t)k_3(t)-t-\left(\int_0^t XP_3\right)I_t,\\
 k_4(u)&=(1+t+u)k_3(u)-(t+u+tu)-\left(\int_0^u P_4\right)I_u .
\end{aligned}
\]
The extra scalar tests \(X^2P_3,XP_4,P_5\) at
the **original** second, third, fourth live rows
give the three remaining quintic ratios. If
\(P_5=X^5-e_1X^4+e_2X^3-e_3X^2+e_4X\), they are
\[
\begin{aligned}
 k_5(t)&=(1+t)k_4(t)-t\,k_3(t)-\left(\int_0^t X^2P_3\right)I_t,\\
 k_5(u)&=(1+t+u)k_4(u)-(t+u+tu)k_3(u)+tu
                                   -\left(\int_0^u XP_4\right)I_u,\\
 k_5(v)&=e_1k_4(v)-e_2k_3(v)+e_3-\left(\int_0^v P_5\right)I_v.
\end{aligned}
\]
At the erased helper the very same \(P_5\)
has zero weighted input, and its true solo raw
read gives
\[
                k_5(z)=e_1 k_4(z)-e_2 k_3(z)+e_3 .
\]
There is no scalar integral term on this row
because its own physical weight is zero. This is
an affine equation in the three reciprocal
heights. It divides only by the nonzero raw \(H_z\),
not by the erased weight.

## Actual inverse heights and finite cases

Write \(K(X)=XQ_{\rm off}(X)\), and
\(L_i=W_iQ'(X_i)F_i\) for the actual unscaled old
sixth print \(F_i\). The two inherited \(L\)'s
are zero; the two first appended \(L\)'s are known,
live and distinct. The checker computes them
from the actual first-nine-plus-self feature
inverse and the single genuine earlier-clean
proportionality tap. Only the last appended old
label \(f\) retains its print amplitude.
Let \(s\) be the original first proper clock,
before normalization. The erased cardinal
condition fixes the shift \(b=L_z\), and the
reciprocal on each live site is
\[
            I_x=\frac{6K(s)}{K(x)}\,\frac{b-L_x}{b-L_s}.
\]
When \(z=f\), this is an affine function of the
single parameter \(1/(b-L_s)\). Otherwise \(b\)
is fixed and the missing old amplitude occurs
at one of the four live sites. If it is the first,
the three reciprocals are proportional to the one
free \(1/(b-L_s)\); otherwise exactly one reciprocal
is free. The original quintic constraint therefore
fixes the missing control if its slope is live.
No existence of the full future helper or old-final
taps is needed for this necessary reduction.

At the completely split prime 1237, all 25920
ordered heads have a live slope and all three
recovered reciprocals are live. The first
two actual rows determine the affine
\(A_r h_r/h_r\) law, with \(h_r=H/w\) used
only on those live rows. The actual third
\(P_3\) solve tests its independent \(A_r h_r\)
read; it fails in 25848 heads. The same original
fourth \(P_4\) solve tests its own \(A_r h_r\)
equation in the other 72 residue heads, and it
fails throughout. This is a test of **joint**
necessary readouts; a nonzero third residue
alone is not asserted at all assignments.

For the characteristic-zero transfer, the
affine slopes and reciprocal guard factors
are units in the finite free ordered-root
algebra, as checked on every split fiber.
The two recovered actual marked residuals
generate the unit ideal in its residue product:
every factor has at least one nonzero read.
A residue coefficient combination giving \(1\)
lifts to an element whose multiplication determinant
is a unit at 1237. It is therefore invertible in
the rational ordered-root algebra. Thus the two
actual marked residuals cannot share a zero at
any real assignment, even when both individual
unit tests are not global.

## Exact replay

The included script pins the actual old source,
checks the original scalar primitive formulas,
and enumerates all \(15\cdot4\cdot6\cdot3\cdot24\)
chronologies. It does not use an all-live fifth
placement or the erased-fourth proof as a premise.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
