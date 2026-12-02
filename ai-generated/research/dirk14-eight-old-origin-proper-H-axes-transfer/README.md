# A proper vertical H axis cannot be joined by an origin axis in the restored 8+12 fold

Use the actual regular [restored 8+12 fold](../dirk14-eight-old-restored-forced-origin/README.md)
with all individual late weights nonzero. We allow arbitrary old
overlaps, repeated labels, and signed or zero numerical pools.
Suppose the true second defect $H=D_2$ is supported at exactly
two different numerical labels, one $X=0$ and the other a proper
nonzero $p$. This includes genuine vertical pairs at both labels.
The local argument from the
[earlier two-support calculation](../dirk14-eight-old-vertical-d2-two-support-cap/README.md#origin-among-the-two-groups)
uses no prescribed old overlaps: it rules out the present branch
before another distinct proper label can enter.

Indeed the forced-origin and strict-rank proof gives $D_0=D_1=0$,
$\dim W_8=4$. Since $H,XH$ are independent and $H\in W_{11}$,
the true $W_{10}$ is $HP_1$. Thus $MH\in HP_1$, where
$M=N^\mathsf T$ in reverse order. Normalize by each actual
live weight, so $h=H/w$ and $\widehat A h=h R$ for one affine $R$.
At any $h=0$ row the scalar laws are pure for $1,X,X^2$,
and this actual $h$ read vanishes.

At the first nonzero label, the exact first power fixes the
self tap at half that label, hence its $h$ is the nonzero
trapezoid value. Thus the label is $p$.
While only numerical labels $0,p$ are available, write $l_p$
for the sum of the *actual* taps into all currently available
$p$ columns. At an origin copy, exact first power gives
$p l_p=0$, so the genuine quadratic defect
$p^2 l_p=0$: no origin copy can carry nonzero $h$ yet.
At a $p$ copy, $p l_p=p^2/2$, so its actual height is exactly
$p^3/6$ on **every** such copy, without inferring equality of
individual coefficients or deleting a stage.

The regular old scalar support floor supplies a different
proper label $u$: it forces at least five distinct off numerical
labels with nonzero pooled late mass, more than the two labels
above. The first different proper label necessarily has $h=0$,
so its precision-two action on $0,p,u$ has the unique pooled
$p$ coefficient
\[
                   \int_0^u \frac{X(X-u)}{p(p-u)}\,dX
                         =\frac{u^3}{6p(u-p)}\ne0 .
\]
But its original $h$ read would then equal that coefficient
times $p^3/6$, and thus cannot vanish. The argument occurs on
the actual available donor prefix, for either sign of the clocks
and regardless of the timing of the intended nonflat origin.
There is no positive prefix through an actual nonzero origin
height in this support case. A third numerical $H$ support,
a different old decoder or restore, and individual physical
zero weights remain separate problems.

## Replay

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
