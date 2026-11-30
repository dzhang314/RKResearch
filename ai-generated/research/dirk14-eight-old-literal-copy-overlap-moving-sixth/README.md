# A genuine moving sixth and seventh in the shared-copy chart

This extends the exact
[fixed seven-row reverse prefix](../dirk14-eight-old-literal-copy-overlap-seven/README.md)
to a guard-uniform one-real-parameter family.
It moves an actual causal head control; it is not a
retuning of scalar scale \(s\) or of an unearned marker.
No scalar attachment, eighth, ninth, or full order result
is claimed here.

## Rational sixth curve

The first five original rows and their marks are unchanged:
the chronology is \(0,1,3/2,2,42/23\), with \(1\) the
literal old-copy overlap. Keep the actual sixth marked
quadratic
\[
           100d^2-135dw+84d+23w^2-42w=0
\]
with \(w\) its clock, \(d\) its causal diagonal.
The rational parametrization
\[
          w=\frac{42-84\theta}{100\theta^2-135\theta+23},
                   \qquad d=\theta w
\]
solves that original equation identically.
At \(\theta=-3/20\) it gives exactly \(w=6/5,d=-9/50\),
with nonzero derivative of \(w\).
Recover its six physical taps from the original
degree-four scalar cardinal equations with \(a_1=6h\);
the replay checks all 54 original low reads on the six
rows in \(\mathbb Q(\theta)\).
In particular the true cubic ratios \(C,R\) are
interpolated on this moving, not frozen, sixth row.

## A no-self seventh with an exact common quadratic

For the seventh set its diagonal exactly zero and
interpolate on the actual preceding six labels, with
scalar target
\(\mathcal T(f)=\lambda[Y^3]f+P(t)[Y^4]f+C(t)[Y^5]f\)
at a candidate clock \(t\). With \(L_1\) the cardinal
of the shared label \(1\),
\[
       D(t)=6-\mathcal T(L_1),\qquad h(t)=JL_1(t)/D(t).
\]
The six physical taps are exactly
\(a_i=JL_i(t)+h(t)\mathcal T(L_i)\).
They already pay all scalar degrees through five
and the actual \(g\) read.

Interpolate the original \(h,Yh\) inputs on the six
preceding labels as \(p_0,p_1\).
Their genuine marked residual numerators are
\[
         D Jp_j+JL_1(\mathcal T(p_j)-q_j),
                    \qquad (q_0,q_1)=(Q,R).
\]
Both divide by the hull of \(0,3/2,2,42/23,w\);
the marked shared site \(1\) is **not** removed as
an ordinary contact. The remaining degrees are three
and four, and their monic common divisor is exactly
\[
  t\left(t^2+\frac{B(\theta)}{A(\theta)}t
                 +\frac{C_0(\theta)}{A(\theta)}\right)
\]
in the exact rational-function field, where
\[
\begin{aligned}
 A(\theta)&=364\theta^2(5\theta-1)(20\theta-23),\\
 B(\theta)&=-714800\theta^4+1328944\theta^3
                 -744333\theta^2+152306\theta-10879,\\
 C_0(\theta)&=1108800\theta^4-2075136\theta^3
                 +1197420\theta^2-258258\theta+19866 .
\end{aligned}
\]
The two full polynomial divisions are additionally
checked. At \(\theta=-3/20\) this gives the same
\(315t^2-46762t+78708\) quadratic as the fixed
seventh proof, up to normalization.
Thus choosing the smaller guarded real root pays
both original marked equations simultaneously;
no double-residual numerical branch inference is used.
The genuine high ratio slots at five off-copy contacts
remain freely interpolable in degree five, as in the
fixed prefix.

## Uniform real guards

On the exact closed interval \([-0.20,-0.10]\), the
replay covers 1,000 rational subintervals by outward
Arb arithmetic. Every rational row and ratio denominator
is verified there; the quadratic has positive
discriminant, its smaller branch is chosen by the
stable formula
\(2c/(-b+\sqrt{b^2-4c})\) for monic coefficients \(b,c\),
and its actual \(D,h\) and the moved sixth amplitude
are strictly nonzero. Every two physical prefix clocks
differ by more than \(0.02\) throughout this corridor.
The homogeneous rational-function equalities were
verified before these interval sign tests.

With SymPy and python-flint:

    python3 -B replay.py | diff - replay.txt
    sha256sum -c SHA256SUMS

Requires the frozen seven-row prefix and the small
polynomial library of the paid-high reverse packet.
