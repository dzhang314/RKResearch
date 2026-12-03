# Matched initial heights at the fourth diffuse double pole

Keep the real restored three-copy rank-four fold of the
[projective fourth double-pole theorem](../dirk14-three-copy-diffuse-projective-double-pole-cap/README.md).
The actual initial reverse rows \(0,1,r,u\) are distinct and
live, \(v\) is separated, and the true third and fourth leading
pivots \(a_2,a_4\) are nonzero. Let \(t=G_r/w_r,\ k=G_u/w_u\).
At the actual double pole \(J_0(v)=S_0(v)=0\), this leaf treats
any of the **three matched** cases
\[
                              t=r^m/6,\qquad m=1,2,3 .
\]
It proves \(\delta=0\) or a genuine numerical clock collision.
Thus the cited theorem excludes the sixth physical reverse row,
even when the fourth proper has erased weight. Neither \(V_7\),
\(R_9\), nor a conjugate-height condition is imposed.

This is a result of the stated old/adjoint architecture and
measured first four rows, not an unrestricted stage bound.

## Original third quadratic and nondeparture

On \(0,1,r\) the three original heights now agree with
\(Y^m/6\). The actual third proper \(u\) retains its original
quadratic and scalar self. One root is \(u^m/6\); at the
other root the true self is \(u/(m+1)\). This is obtained by
factoring the original test as in the
[fourth degree-drop theorem](../dirk14-three-copy-diffuse-fourth-leading-cap/README.md).
The literal other height is
\[
       k=\{uF_3(u)/(m+1)-JF_3(u)\}/\mathcal S(F_3)(u).
\]
It uses only the actual third pivot and earlier separation.

If the first four heights, including \(k\), all match this
monomial, then the two and three actual proper contacts
determine \(\,m_j=\mathcal S(Y^{m+j})/6+
Y^{j+1}/(m+j+1)\), \(j=0,1\), by their exact degrees. A
first proper departure would make the original two marked
laws for \(G-wY^m/6\) require two distinct self values at
one nonzero clock. In the distinct scope, no departure would
contradict independence of \(G\) from \(wP_6\). In the sole
origin-return scope where the first five labels are still
distinct, the fourth proper first also has to match. It
then determines the \(j=2\) ratio. Applying the original
two shifted marked laws to \(Y(G-wY^m/6)\) gives the same
contradiction to independence of \(YG\) from \(wP_6\),
killing the additional origin without identifying its
physical measurements. Thus it is enough to take the
genuinely departing third root in either scope. At \(r=-1\)
the departing \(m=1\) formula actually matches \(m=3\)
through \(u\), and conversely for \(m=3\). These cases are
excluded by the same matching argument, not by an assumption
\(r>0\).

## Finite polar tests on the original rows

Calibrate the actual \(d_4,m_1\) by the third physical scalar
taps and marked read, then specialize the original quartic
numerator and divided square. Obtain \(v=-b_4/(2a_4)\).
The canceled rational numerators of \(v\) for \(m=1,2,3\)
are nonzero multiples of \(u(r+1),ur,ur\), respectively.
The identities \(v\operatorname{den}(v)=\operatorname{num}(v)\)
on the original \(a_4\ne0\) chart therefore guard the
canceled clock denominators. All remaining denominators
used below are powers of the live \(a_2\) numerator and
these previously justified factors.

Use the two actual comparisons \(J=J_0(v)/v^3\) and
\(S=kS_0(v)/v\), and the finite \(D=k\delta/v\).
The replay independently recomputes \(D\) on these
literal rows and identifies it with the exact generic
projective coefficient expression before specializing it.
Thus the value tested is the same signed discriminant
root as in the projective proof, not an arbitrary square
root at the double pole.

The common factors of the two comparison numerators
only give guarded factors or factors of the numerator
of \(D\). For a possible simultaneous zero outside that
gcd, take both resultants of the two quotient polynomials,
once in \(u\) and once in \(r\). Only the following pairs
of numerical coordinate sets can survive the original
clock guards:
\[
\begin{array}{c|c|c}
 m & r & u\\ \hline
 1 & 5,\ 1/5 & 10/3,\ 2/3\\
 2 & 10/3,\ 3/10 & 5/2,\ 3/4\\
 3 & 3,\ 1/3 & 12/5,\ 4/5 .
\end{array}
\]
Each Cartesian product is checked without filtering on
approximate roots. The two actual comparison zeros in
each row of the table force \(v=r\) or \(v=1\) on the
original measured clock; the other two combinations fail
at least one of the original numerators. This exhausts both
the common-factor and the residual intersections.
Consequently every guarded separated pole in scope has
zero signed discriminant and is covered by the already
verified live/erased obstruction.

## Exact replay

The generic original coefficients are pinned at
`b6ff1791`. The comparison and projective expression are
those of `c1a49f5b`, and the genuine monomial
departure is the branch used in `b71135b3`.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python -B replay.py | diff -u expected.txt -
