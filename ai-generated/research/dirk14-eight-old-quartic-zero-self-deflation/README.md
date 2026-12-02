# Exact collision deflation for the two zero-self DIRK14 ninth reads

This is a **necessary-equation reduction**, not a completed ninth,
a general exclusion, or a change of real width. It applies to the
separated constant-cofactor quartic reverse fold of the
[exact moved scalar/eighth attachment](../dirk14-eight-old-quartic-moving-scalar-eight/README.md).
It removes a collision factor in the zero-self branch without
assuming a nonzero auxiliary projected pairing polynomial. It does
not exclude a genuinely repeated new topology.

## Two original zero-self equations

Write $Y=X/\eta$ for $\eta\ne0$, and keep the eight already
paid physical reverse rows with one proper co-site pair. Let
$E_6$ be the monic hull in physical reflected coordinates of
their six distinct nonzero labels. Let $L_3$ be the monic hull
of the three remaining non-last proper sites; these are assumed
distinct and less than $1$ in this negative old orientation. Set
$\Phi=(X-1)(X-X_*)(X-X_b)$, $W=X\Phi$ and $\Omega=WE_6L_3$.
The nonzero constant height cofactor is $U$, the first reverse
origin has height zero, and each proper pooled height at $t$
is $tU/M_\Omega(t)$, where
\[
 M_\Omega(t)=\int_0^1\frac{\Omega(X)-\Omega(t)}{X-t}\,dX.
\]
This is a polynomial even off the scalar sites. At a proposed
ninth $t$, it is exactly the cardinal numerator if $L_3(t)=0$.
In the separated live scalar chart that numerator is nonzero.

Let $p\in P_6$ in normalized coordinate represent
$h+\kappa g$ on the eight actual rows, where $\kappa$ cancels
the two heights at the repeat (its value there is the true
pooled height). Let $M$ be the normalized hull of these
seven distinct labels including zero, $n=[Y^6]p\ne0$ and
$m=[Y^6]\operatorname{rem}_M(Yp)/n$. With $d=Y-m$ put
$f=nM-dp\in P_5$. Thus $-f$ represents
$(Y-m)h+\kappa(1-m)g$ on the same actual inputs.
A zero-self ninth must give zero action on each of these two
discrepancy inputs: they are zero on every earlier physical
coordinate, and its own coefficient is zero.

Subtract the true scalar primitives from the corresponding
low marked targets. At $y=t/\eta$, the two adjusted targets
are
\[
 V_0=h\,\widehat L_0(t)-Jp(y),\qquad
 V_1=h\,C(y)+Jf(y).
\]
Here $C$ is the actual cubic coming from the two marked
laws and the scalar coefficient map, namely
$R-mQ+\kappa(1-m)+\mathcal T(f)$. It has
$p(y_i)C(y_i)=-Jf(y_i)$ at the six paid proper sites:
the represented input agrees on the original rows, and
taking the weighted pair mean cancels $g$ at the repeat.
There is no correction from the high sixth scalar output
for this input because $\deg f\le5$.

For the first read let $P_0\in P_5$ in physical reflected
coordinates interpolate $Jp(y_i)/p(y_i)$ on the same six
proper sites. All these ratios are live and are taken
from those actual rows. The remaining high sixth-power
scalar target in this subtraction has the uniquely
forced common receiver correction in the
[positive projected receiver proof](../dirk14-eight-old-quartic-null-projected-ninth/README.md).
The other terms in the first read have degree at most
three, so the same correction applies to $P_0$ itself:
\[
 \widehat L_0(t)=P_0(t)+[X^5]P_0\,E_6(t)K(t),\qquad
 K(t)=\frac{\Lambda((L_3(X)-L_3(t))/(X-t))}{\Lambda(L_3)}.
\]
The functional $\Lambda$ is the true exterior integral
with positive density from the projected proof. Its
denominator is strictly positive when all three receivers
are below $1$, and $K$ is a polynomial of degree at most
two in $t$. No division by a prospective receiver
difference or by an auxiliary pairing at that receiver
is used.

## Both numerators have the exact same collision divisor

After substituting the actual scalar height, multiply by its
live cardinal numerator. The two necessary original
zero-self equations at an unused $t$ are exactly
\[
 R_0(t)=tU\widehat L_0(t)-M_\Omega(t)Jp(t/\eta)=0,\qquad
 R_1(t)=tU C(t/\eta)+M_\Omega(t)Jf(t/\eta)=0 .
\]
Both numerators vanish at $t=0$ since the primitives
have zero constant term. At any known proper site $x_i$,
$E_6(x_i)=0$ and the actual earlier scalar cofactor match
is $M_\Omega(x_i)p(x_i/\eta)=x_i U$. By the exact original
interpolation identities for $P_0,C$, it follows
immediately that $R_0(x_i)=R_1(x_i)=0$. Consequently the
single monic factor $tE_6(t)$ divides **both** polynomials
before choosing any candidate ninth root. There is no
statement that dividing by this factor preserves a genuinely
repeated candidate, where the original distinct-node scalar
formula is not the literal physical geometry.

The raw degrees of $R_0,R_1$ are at most $19,18$.
The two monic quotients have degree at most $12,11$.
At a separated ninth with $t\ne0$, $E_6(t)\ne0$ and
$M_\Omega(t)\ne0$, test their two remainders modulo
the true $L_3$ instead. They are both of degree at most two.
Their vanishing is equivalent to the two original
zero-self reads, not necessarily to all high equations
without an additional sufficiency guard. This reduction
discards the flat co-site zeros automatically; it does not
replace real-root, scalar mass, physical clock, or remaining
high checks. It does not claim that every unsaturated
solution is a collision.

## Replay

The written proof is symbolic. An independent exact
rational specialization checks the two univariate
divisions, cardinal divided differences, and remainder
tests. Those specializations are not RK tableaux.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
