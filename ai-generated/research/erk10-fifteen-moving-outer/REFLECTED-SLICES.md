# Two full rational reflection slices of the moving outer chart

Retain only the three origin-root scalar moments of the moving
split-\(q\) chart, with literal distinct labels and \(c\ne0,1\).
Use \(x=y-\tfrac12\) and \(\mathcal L(P)=I((1-y)P)\).
Neither the three cubic root roles nor \(d,e,a,b\) are fixed.
Two attractive reflected ansätze are impossible over the rationals.
The fully asymmetric chart, generic affine-cofactor branch, and
other widths are not covered.

## A reflected outer triple

If \(\{g,h,R\}\) reflects into itself under \(y\mapsto1-y\),
its cubic is \(U=x^3-r^2x\) for some rational \(r\ne0\).
The first moment gives \(r^2=\alpha/\beta\), with
\[
 \alpha=\frac{15c^2-20c+7}{50400},\qquad
 \beta=\frac{7c^2-9c+3}{2520}.
\]
The quadratic numerator of \(\beta\) has discriminant \(-3\),
so the pivot is nonzero over the rationals. Avoid dividing
by either \(f\)-row moment. Let
\(U^*=\beta x^3-\alpha x\); the two remaining actual equations
in \(f\) imply
\[
 \mathcal L(U^*yM)\mathcal L(U^*H)
 -\mathcal L(U^*M)\mathcal L(U^*yH)=0 .
\]
The primitive part factors as
\[
\begin{split}
 &(3c-2)(5c^2-9c+3)\\
 &{}\cdot(2100c^6-6510c^5+7995c^4-4868c^3
                    +1502c^2-216c+12).
\end{split}
\]
The quadratic and sextic are projectively rootless modulo
\(2\) and \(11\) respectively, including their leading terms.
At the sole possible rational \(c=2/3\), the forced squared
radius is \(3/20\), not a rational square. This covers every
chronological choice of which member is \(R\).

## A reflected whole tail quartet

If instead \(\{f,g,h,R\}\) reflects into itself, write the
monic hull \(T=(y-f)U=x^4+u x^2+v\).
The exact two moments \(\mathcal L(TM)=\mathcal L(TH)=0\)
are a two-by-two linear system for \(u,v\). Let \(\Delta\)
be its determinant, with this column order, and let
\(u_N,v_N\) be its Cramer numerators. The scaled true hull
is \(T^*=\Delta x^4+u_N x^2+v_N\). The pivot is
\[
 \Delta=\frac{(c-1)(2c-1)
                   (105c^4-168c^3+86c^2-16c+1)}{25200}.
\]
The quartic factor is projectively rootless modulo \(17\),
\(c=1\) is a forbidden clock, and all of \(c=1/2\) was already
excluded by the full split test modulo \(13\). Thus there is
no rational singular-pivot escape.

Since \(f\) must be a true root, the first outer equation
implies that \(T^*(f)\) and
\[
 \mathcal L\!\left(J(M)\frac{T^*(y)-T^*(f)}{y-f}\right)
\]
vanish simultaneously. The quotient is a polynomial at all
values of \(y\). The exact resultant in \(f\) has degree \(50\)
in \(c\); after removing only factors of \(\Delta\),
its sole remaining factor has degree \(8\) and is projectively
rootless modulo \(11\). The test includes \(c\) with a pole at
\(11\). The exact factor is
\[
\begin{split}
 &980000c^8-2940000c^7+3724000c^6-2572500c^5\\
 &\qquad{}+1047725c^4-254100c^3+35280c^2-2520c+72.
\end{split}
\]
This covers all three pairings of the quartet, not just the
selected role \(f\) paired with \(R\).

## Replay

    python3 -B mirror_outer.py | diff -u mirror-exact-audit.txt -

The exact audit prints each factor and its projective-root
certificate. The reductions to the two scalar ansätze are
mathematical; the source does not claim an unrestricted
Lean stage exclusion.
