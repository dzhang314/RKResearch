# Seven seed labels in rank-nine terminal slack force the single seventh step

Let an original strictly explicit 25-stage tableau have ordinary
rooted order sixteen over a field with \(16!\ne0\).
Use true rooted grade \(j\) (size minus one), original
\(F_j,E_j,f_j\), reflected clock \(y=1-A\mathbf1\), and
\(d=2A^{\mathsf T}(yb)-y^2b\).
Assume
\[
                  f_8=9,\quad A^{\mathsf T}b-yb=0,\quad
                         \dim L_6=6,\quad e_t\notin E_8
\]
at the physical last stage \(t\). If there are exactly
seven distinct numerical seed labels, then \(f_7=7\).
In the surviving seventh-seven chart, all physical live
nonunit zero-seed sites have distinct labels, and the
numerical origin label on those sites can occur only at
the actual origin. This is not an exclusion of \(f_7=7\).

## 1. The exact signed fibre kernel

For each seed label \(a\) let \(d_{[a]}\) be the true
physical row equal to \(d\) at label \(a\) and zero elsewhere.
The seven rows are independent because their physical
supports are nonempty and disjoint. The degree-six
Lagrange polynomial for \(a\) makes \(d_{[a]}\) an
original signed probe on \(E_7\), at cost \(7+6+3=16\).
Each row therefore annihilates \(E_7\). Its signed pool
is zero by the same Lagrange test on the constant, so it
kills **every** scalar evaluation as well.

Write \(\Theta\) for the joint fibre map on physical
columns. Its annihilator row span is terminal-zero.
The [rank-nine census](../erk16-width25-eighth-nine-backward-census/README.md)
gives \((E_8^\perp)_{t=0}=dK[Y]_{\le5}(y)\), of rank six.
All these six rows are in the span of the seven
\(d_{[a]}\) (their physical coefficient on a fibre
is a constant times \(d_i\)). Thus that span meets
\(E_8^\perp\) in exactly six dimensions: \(\Theta\) has
rank one on \(E_8\), and hence on \(F_8\) since it kills
the scalar part. In particular
\[
                               \dim(F_8\cap\ker\Theta)=8.      \tag{1}
\]
If \(f_7=8\), this kernel is \(F_7\).
Multiplying by the genuine clock \(C=\operatorname{diag}(c)\)
scales each fibre read by its own clock, so
\(CF_7\subseteq F_8\cap\ker\Theta=F_7\).
But the
[paid outgoing Hermite gain](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean)
at grade seven would then force \(f_8\ge8+4\).
The rank-nine census has \(7\le f_7\le8\), so \(f_7=7\).

In that case \(F_7\) is still noninvariant by the same
paid gain. Since \(F_7+CF_7\subseteq F_8\cap\ker\Theta\),
equation (1) gives
\(F_8\cap\ker\Theta=F_7+CF_7\).
The census earns \(f_6=6,\ f_5=5\) at exactly seven
labels. Thus the single sixth-to-seventh step has the
individual zero reads of the
[compensated physical visibility lemma](../erk16-width25-eighth-nine-one-clock-leakage/README.md).
They persist under \(C\): \(F_8\cap\ker\Theta\) vanishes
at every site in \(J=\{i:d_i=0,\ y_i b_i\ne0\}\).

## 2. Distinct nonunit live sites with no literal terminal premise

Choose \(\ell\in E_8^\perp\) with \(\ell_t=1\).
For any \(i\in J\), use the genuine axis combination
\(e_i-\ell_i e_t\in E_8\) from compensated visibility,
and write it as \(p_i(c)+v_i\), \(\deg p_i\le8,\ v_i\in F_8\).
Both the axis combination and the polynomial are killed by
\(\Theta\), the first by its true support off the seed,
the second by its zero pools. Thus \(v_i\in F_8\cap\ker\Theta\).
Since no site of \(J\) is the terminal, the preceding
individual visibility gives
\[
                               p_i(c_j)=\delta_{ij}\quad(j\in J).
\]
This separates every two physical \(J\)-clocks.
If \(i\in J\) is not the physical origin, the genuine pure
origin anchor gives \(p_i(0)=0\); the displayed identity
gives \(p_i(c_i)=1\), so \(c_i\ne0\).
These distinctions do not imply that the terminal itself
is a literal axis or has any prescribed scalar model.
