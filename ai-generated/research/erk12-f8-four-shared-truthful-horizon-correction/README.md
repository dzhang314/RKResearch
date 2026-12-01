# Corrected physical horizon for the truthful weighted p branch

This packet corrects the normalization in the
pure-cubic part of
[the original truthful-p note](../erk12-f8-four-shared-truthful-average-veto),
[its interleaved extension](../erk12-f8-four-shared-interleaved-truthful-veto),
and therefore the truthful non-dark case of
[the terminal dispatch](../erk12-f8-four-shared-terminal-veto).
Those original files are not edited here.
The independent-action and nonzero dependent-\(M_p\)
vetoes are unaffected: their relevant mixed-leaf
equation is used together with \(F_h(z)=0\),
so the homogeneous rescaling loses no constant.
The dark whole-H terminal argument is also
unaffected, being stated in the actual physical
coordinates.

Keep the original hypotheses of those notes
on the actual \(F_8\), old decoder, rough
raw \(p,p\) twins with true quartic weighted
average, distinct live labels, fusions and
relative \(p,p,t\)-first chronology.
The corrected claim excludes this truthful
branch for every guarded real
\[
                             p_{\rm phys}\ne-\tfrac12.
\]
In particular it excludes **all positive
clock \(p_{\rm phys}\)** in that scope.
The real exterior resonance \(p_{\rm phys}=-1/2\)
is not excluded by this proof.
There is no unrestricted stage exclusion.

## The actual mixed leaf under normalization

Use \(p=1\) units only for the old algebra:
\(Y=Y_{\rm phys}/p_{\rm phys}\).
The physical primal clock at the mixed leaf
is then \(1-p_{\rm phys}Y\), not \(1-Y\).
The actual nonzero normalized functional on
\(N\) satisfies
\(\mathcal F(z)=1\) and
\(\mathcal F((1-p_{\rm phys}Y)z)=0\), hence
\(\mathcal F(Yz)=\tau\) for
\(\tau=1/p_{\rm phys}\).
The local variable \(\tau\ne0,1,t,r\)
is the actual other endpoint in these units.
For a genuine first interleave before \(r\),
the transported version uses the first
unshared clock \(s\) in place of \(r\);
then likewise \(\tau\ne s\).

At \(1,t,r\), write
\(\mathcal F=a e_1+b e_t+c e_r\) on \(N\).
The true cubic profile is \(z_1=0,z_t=1,z_r=\rho\).
Its profile is \(R\) times a nonzero affine
polynomial with its single zero at \(1\),
so \(\rho\ne0\) on the original distinct guards.
Therefore
\[
 b=\frac{\tau-r}{t-r},\qquad
 c=\frac{t-\tau}{\rho(t-r)}.
\]
All original old alias formulas are homogeneous
and unchanged; \(B\) is the actual \(r\gets t\) tap
(or \(s\gets t\) in the genuine interleave).
With \(m_t=-t^2(t-1)^2/4\) and the old latent
ratio,
\[
 a=b t^2(2t-3)+c r^2(2r-3)-6ct(t-1)B,
 \quad
 4t(t-1)(t-\tfrac12)B=K_r,
 \quad
 K_r=r^2(r-1)^2-\rho t^2(t-1)^2.
\]

## Exact corrected resultant and singular branch

The highest pure unary functional is still
\[
                  A(f)=aI_1 f+bI_t f+cI_r f+m_t[Y^3]f.
\]
Use the actual cubic interpolation of
\(0,0,1,\rho\) at \(0,1,t,r\).
The exact resultant in \(B\) of the numerator
of its \(A(f)\) equation and the original
causal tap equation is
\[
                      4rt(t-\tau)(r-1)(r-t)(t-1)K_r.
\]
All listed factors apart from \(K_r\) are
nonzero original support guards; in
particular \(t\ne\tau\) is the physical
nonendpoint condition. Thus \(K_r=0\).
Then \(B=0\) unless \(t=1/2\).
At that value the same original cubic
equation is
\[
       \frac{B(2\tau-1)}{16r^2(r-1)^2(2r-1)}=0 .
\]
It also forces \(B=0\) because
\(t\ne\tau,\ r\ne t\).
There is no division by the possibly zero
rank pivot \(t-1/2\).

At \(K_r=0,\ B=0\), for the actual monic
\(S=Y(Y-1)(Y-t)(Y-r)\) the remaining
highest defect is exactly
\[
                         A(S)=\frac{t^2(\tau+2)(t-1)^2}{5}.
\]
This corrects the earlier special-horizon
value \(3t^2(t-1)^2/5\).
For \(\tau\ne-2\) this is the required
sharp contradiction. The same proof after
\(r\mapsto s\) is valid on the previously
proved enlarged causal \(W_3^*\), including
when the actual final shared \(r\) is terminal
and the dark branch is excluded by the
terminal cardinal.

At \(\tau=-2\) the exact high functional
actually vanishes on the **entire** enlarged
space \(\{f\in YP_3:f(1)=0\}\), after
\(K_r=0,\ B=0\). This is verified on its
three monomials \(Y^j(Y-1),\ 1\le j\le3\).
Thus checking that extra prefix direction
does not settle the exterior exception.
No complete algebraic tableau, or a negative
conclusion elsewhere in the width-20 search,
follows from that reduced payment alone.

## Replay

Python 3 and SymPy; no sibling is needed
for this exact normalization and algebra
replay.

~~~sh
set -o pipefail
python3 -B verify.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
