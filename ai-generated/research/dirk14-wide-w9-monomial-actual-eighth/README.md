# A literal rational monomial eighth in the wider-W9 branch

This is a positive local **eight-row prefix, 80 original
comparisons**, in the separate \(B_0=0\) monomial case of the
[affine primitive branch](../dirk14-wide-w9-affine-primitive-seventh-gate/README.md).
The inherited degree-two physical \(Q\) and cubic \(S\) are
both live. No signed scalar attachment or ordinary order
is claimed.

Write the first two normalized proper labels as \(1,-1\).
Take the next two labels \(z,v\), with live heights
\(p(Y)=Y^4\). Let \(s=z+v,t=zv\ne0\), all four proper labels
distinct and nonzero. Their adjusted primitive ratios are
\(V=Y/5,\ W=Y^2/6\). With \(M=Y(Y^2-1)(Y-z)(Y-v)\), let
\[
 r_2=Y^6-(Y+s)M,\quad K=\mathcal L M,\quad JM+pK=MC,
       \quad Jr_2-pV_2=MB_2 .
\]
The cubic \(K,V_2\) are their true earlier interpolants:
\(K=-JM/p,\ V_2=Jr_2/p\) at the four earlier labels.
The exact rational formulas give
\[
 C=Y/2+sY^2/(6t),\quad B_2=-sY/2-(s^2+2t)Y^2/(6t).
\]
At a separated fifth with the same monomial height,
the literal scalar hull gives self \(C(Y)\), and its
third original divided mark is
\[
                   (Y+s)C+B_2=Y^2(sY+t)/(6t).
\]
Thus \(w=-t/s\), when separated, pays this mark, with
true self \(w/3\). Its first two marks already follow
from \(Jp=pV\) and \(J(Yp)=pW\).

For the exact physical fixture choose \((z,v)=(2,3)\)
in those shape units and scale all proper clocks by \(1/4\).
The eight literal reverse clocks are
\[
  0,\ 1,\ 1/4,\ -1/4,\ 1/2,\ 3/4,\ -3/10,\ 1 .
\]
Here the two entries at \(1\) are physically separate.
With \(g=1/6,-1/6\) at those two positions respectively,
and zero elsewhere, the raw height vector is exactly
\(\kappa(Y^4-6g)\), with \(\kappa=-4/27\) fixed by the
first-proper formula. Its raw returning height is \(2\kappa\),
so the effective height after the original read contraction
is the same monomial. The first and second true marks
follow from the already prescribed scalar \(P_5\) and \(Ag\).
For the third use the **literal** input identity
\(Y^2h=\kappa(Y^6-6g)\), which reads both physical copies,
not a scalar-pooled surrogate. The last \(P_6+g\) square
has independent Vandermonde powers on seven numerical
labels and the original opposite-pair separator.
It sets the one unused scalar sixth output to pay the
third mark. The returned literal self is \(1/2\);
the fifth-proper self is \(-1/10\). The executable rebuilds
all eight exact rational rows and tests all ten prescribed
features on each, not just the hull factors.

This does not supply any weighted scalar rule, high adjoint
moment or full tableau. All earlier and later comparisons
are on the original literal stage inputs.

## Replay

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
