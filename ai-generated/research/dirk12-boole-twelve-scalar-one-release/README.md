# Twelve scalar sites by releasing one clock: an all-height first-tap obstruction

The [18-stage Boole DIRK12 construction](../dirk12-eighteen-factorial-boole/README.md) has thirteen scalar sites. Retain 0, 1 and all three integrated copies. Remove two of the other eight fixed sites, then add one moving rational site $t$. This would give 17 rows if the same reverse structure worked. Assume all scalar weights are nonzero and the first three nonterminal reverse rows use distinct retained clocks outside the three copies. The released clock may be any later ordinary row; it has no height bound.

This proof rules out a factorial-paid literal reverse fit in this **specific** family, by the first actual terminal tap. It does not exclude a rational continuation with outside-prime denominators, a released clock used earlier, or any unrestricted 17-stage tableau.

## Reduce the moving-clock condition to a linear equation

For the eleven retained sites $U$, let $P_U$ be their nodal polynomial and let $I$ be exact integration from 0 to 1. The weight of the moving row is $I(P_U)/P_U(t)$, so discard a fixed set with $I(P_U)=0$ only under the stated all-live hypothesis. The remaining weights are uniquely determined by scalar degree eleven.

For a fixed early nonendpoint $x$, put $P_x(X)=P_U(X)/(X-x)$. Let $g$ be the cofactor on the ten nonendpoint reverse nodes, with value $1/[x\prod_{z\ne x}(x-z)]$ at $x$. Then the eight homogeneous moments of the cubic defect give $G_x=(A+B x)g(x)$, with two common scalar parameters $A,B$; the terminal $x=1$ has zero defect. Here $G_x$ denotes the coordinate of the bold upright vector $\mathbf G$ at the row with clock $x$. The unique scalar weight satisfies

$$
 \frac{w_x}{g(x)}
  =\frac{I(X P_x)-t I(P_x)}{x-1}.
$$

This is affine in the unknown moving clock $t$. Accordingly, if $h_x=G_x/w_x$ is specified at two distinct fixed early clocks, the two cofactor parameters $A,B$ are affine in $t$. Specifying $h_x$ at a third fixed clock imposes a linear equation in $t$.

## The first three literal rows give finitely many targets

At the first proper reverse ordinate $a=1-x$, the normalized cubic defect is $a^3/6$. At the second ordinate $b$ it is either $b^3/6$ from a trapezoid or $b a^2/6$ with $b=-a$ or $b=2a$. These necessary alternatives follow from the literal second-row power and cubic-action identities, as in the [eleven-site contraction notes](../dirk12-boole-eleven-scalar-contraction/README.md). Retaining redundant alternatives here is harmless.

At the third ordinate $c$, the three normalized nonterminal taps against $y,y^2,y^3$ are determined by their invertible three-by-three matrix. Their right sides are $c^2/2,\;c^3/3+h_c,\;c^4/4+3c h_c/2$. The taps are affine in $h_c$; the literal cubic-action equation is consequently quadratic in $h_c$. The program finds every rational root, including leading drops, and plugs it into the linear moving-clock equation above. An identically zero polynomial or moving-clock equation would be reported as a free family. None occurs. The program then checks all original early row identities in the recovered rational configuration.

The exact enumeration obtains **5,412** distinct all-live configurations with the first three chronological rows consistent. None has all scalar weights in the factorial localization. Independently, **none pays the first actual terminal tap**, $w_x(1-x)/(2 w_1)$. This last result does not assume that the later rows satisfy either order-seven top constraint.

Run from the repository root:

~~~sh
python3 -B ai-generated/research/dirk12-boole-twelve-scalar-one-release/one_release.py \
    ai-generated/research/dirk12-eighteen-factorial-boole/paid19-reverse-fit.json
~~~

An optional second path writes the canonical rational survivor list. The output records its hash without publishing a generated list of several thousand cases. The underlying cleared second-row factor has a portable [Lean check](../../lean/RKCert/ReviewedNative/DIRK12BooleElevenReverseCore.lean); the one-clock census is exact rational arithmetic.

[The two top pairings also rule out a rational continuation](TOP-LINE.md) for the same fixed-first-three family, without imposing factorial payment.

[The early-clock variant](EARLY-RELEASE.md) yields a rational width-17 witness but is also excluded over the factorial localization.
