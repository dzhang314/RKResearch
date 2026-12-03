# A compensated weighted inverse bank has zero diagonal at the third genuine nonzero debut

**Exact statement.** Work over a characteristic-zero field.
Let \(T\) be the actual lower triangular matrix in a
compensated physical chronology, \(X=\operatorname{diag}(x)\),
\(\beta\) the retained ordinary column, and \(R\) a charge.
For polynomial \(p\), write \(\beta p\) for coordinatewise
\(\beta_i p(x_i)\) and \(I\) for the primitive anchored at
zero. Assume the genuine equations
\[
\begin{gathered}
 T(\beta x)=\beta x^2/2-R,\qquad
 T(\beta x^2)=\beta x^3/3-R,\qquad TR\in RP_1,\\
 T(\beta p)-\beta Ip\in RP_0 \quad (\deg p\le3),\qquad
 T(\beta p)-\beta Ip\in RP_1 \quad (\deg p\le4).
\end{gathered}
\]
Here \(RP_j\) means one polynomial of degree at most \(j\)
on each actual row, multiplied entrywise by \(R\).
Let \(a,b,z\) be the first three distinct nonzero
numeric labels with an actual \(\beta\)-live raw,
taken at their true chronological debuts. Then the
first two debuts are \(R\)-live, and the literal third
diagonal is zero. If its charge is zero, necessarily
\[
                    (a+b)z=4ab,\qquad 3z^2=10ab.
\]
Over the reals, this gives the unordered ratios
\(\{a/z,b/z\}=\{(6+\sqrt6)/10,(6-\sqrt6)/10\}\).
There is **no** support assumption \(R_i=0\) when
\(\beta_i=0\), no assumption of a two-carrier defect
in a parent method, and no assumption on any
same-clock raw following its debut.

## 1. The first two actual weighted debuts carry charge

Through the strict prefix before the \(b\) debut,
\(\beta x^2=a\beta x\) for every physical raw, even
with arbitrary zero ordinary weights or repeated labels.
Causality makes the corresponding two forward inputs
proportional there. Subtracting \(a\) times the first
mate from the second gives at the actual \(a\) debut
\((a-1)R_a=\beta_a a^3/6\ne0\).
Thus \(a\ne1\) and this same calculation gives
\(R_i=\beta_i a^3/[6(a-1)]\) on the prior \(a\) rows,
zero elsewhere in that strict prefix.
At the \(b\) debut, suppose \(R_b=0\). The true
\(TR\in RP_1\) makes the total tap into the earlier
ordinary \(a\) entries zero, since their charges
have just been identified and all other earlier
charges vanish. The two scalar mates now read only
the own diagonal of the genuinely new weighted
\(b\) coordinate, demanding both \(b/2\) and \(b/3\).
Thus \(R_b\ne0\). No same-clock shear was used.

## 2. The third diagonal and, separately, its possible neutral charge

Take \(p=x(x-a)(x-b)\). The commutator
\(K_T=XT-TX-T^2\) on \(\beta p\) lies in \(RP_1\):
expand \(T(\beta p)=\beta Ip+\lambda R\), use the
degree-four strip on \(xp,Ip\), the true \(TR\)
head strip, and \(xI-Ix-I^2=0\) for its scalar
part. By triangularity \(\beta p\) and its first
and second advances vanish through both first
debut rows. Hence this affine head coefficient has
two distinct zeros at the nonzero charges just
earned; it is identically zero. At the actual
\(z\) debut, where \(\beta_zp(z)\ne0\), the
literal \(K_T(\beta p)\) entry is
\(-T_{zz}^2\beta_zp(z)\), since all earlier
inputs are zero. This forces \(T_{zz}=0\),
independently of the value of \(R_z\).

Now \(T(\beta p)\) and \(T(\beta xp)\) are
both zero at that third row, by the earned
zero diagonal and actual strict prefix. If
\(R_z=0\), their true scalar models give
\(Ip(z)=I(xp)(z)=0\). Dividing only by the
nonzero \(z^2/12,z^3/60\) in the anchored
primitives gives
\(3z^2-4(a+b)z+6ab=0\) and
\(12z^2-15(a+b)z+20ab=0\).
Subtract four times the first from the
second to obtain \((a+b)z=4ab\), then
\(3z^2=10ab\) from the first. Over the
reals their ratios are the roots of
\(r^2-6r/5+3/10\).
Finally the \(p\)-fit gives \(R_a/\beta_a,
R_b/\beta_b\) proportional to \(Ip(a),Ip(b)\)
with common nonzero scale: \(Ip(a),Ip(b)\)
cannot both vanish for distinct nonzero \(a,b\)
(the two tests would give \(a=2b\) and \(b=2a\)).
This exact calibration is independent of
any separate obstruction to neutral charge.

## Replay

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

Both stdlib modes check the quartic and quintic
anchored primitives, the integration commutator,
and the neutral elimination with exact polynomial
sampling or coefficient formulas. The statement
does not assert realizability of the compensated
bank as an RK method or a new stage bound.
