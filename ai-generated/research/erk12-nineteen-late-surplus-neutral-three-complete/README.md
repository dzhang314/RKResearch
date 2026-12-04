# The entire neutral three-adjoint case of the late-surplus aligned chart is empty

**Theorem.** No real ordinary order-twelve nineteen-stage strictly
explicit tableau has simultaneously
\[
 \begin{gathered}
 bA=b(I-C),\quad (f_5,f_6)=(5,7),\quad F_6=F_5+CF_5,\\
 W=L_5=\operatorname{Ann}E_6,\quad \dim(W+WC)=6,\quad
 q=\dim(W/K)=3,\quad \operatorname{diag}(b)F_6\subset K ,
 \end{gathered}
\]
where \(K\) is the maximal clock-invariant part of \(W\). No hypothesis
on the primal head length \(r\), the seventh or eighth rank, signs,
position of a core clock, or repeats is imposed. Thus, in the
single-escape \(q=3\) late-surplus chart, the only possible situation
is **nonneutral \(r=2\) or \(r=4\)**: neutrality is automatic
at \(r\ge5\), \(r\ge2\), and the [independent purely forward
three-head exclusion](../erk12-nineteen-late-surplus-forward-heads/README.md#1-the-actual-spaces-needed-for-the-transfer)
removes \(r=3\). The theorem itself is independent of that
three-head exclusion. This is not an unrestricted lower bound.

The idea is that the first four scalar primitives determine an
impossible relation among the first three actual interior nodes at
which they can be measured. Although the fifth adjoint rank is five,
its extra invariant row has already been identified: it is the
ordinary score at the doubled clock, with at most a terminal-in-reverse
correction. Removing it in the actual equations is what makes
the fixed algebraic test possible.

## 1. Genuine rows and the two new ordinary clocks

Use the [actual invariant-support theorem](../erk12-nineteen-aligned-resonant-adjoint-support/README.md)
and the [ordinary commutator](../erk12-nineteen-aligned-paired-clock-commutator/README.md).
The reverse matrix \(N\) is strict in reversed physical order.
Rescale \(Y=I-C\) and \(N\) by the **physical half clock**
\(t\), an interior fixed Lobatto node, so the half clock is
now \(1\) and its double \(2\). In particular this final scaling
is generally not normalization by the support clock of the original
second adjoint. Use \(B=v+2d\) in the earlier normalization of \(d\),
so \(B\) is unchanged, and divide its earlier \(g\) by the square
of that earlier half clock so the following identities hold:
\[
 \begin{split}
 N(YB)&=\tfrac12Y^2B+2g,\\
 N(Y^2B)&=\tfrac13Y^3B+\tfrac43g,\\
 N(Y^3B)&=\tfrac14Y^4B+(2-Y)g,\qquad Ng=(1-Y)g .              \tag{1}
 \end{split}
\]
Here \(v\) denotes the ordinary reversed \(b\)-column; \(d\) is
a nonzero scalar multiple of the genuine localized second adjoint.
It need not be at the newly normalized half clock. We have
\[
 K=\langle d,Z\rangle,\qquad Z=B^2-\eta e_{\rm orig},\qquad
 W=K+g\mathcal P_2(Y).                                         \tag{2}
\]
In (2) \(B^2\) means **localization** of \(B\) to the clock \(2\),
not an entrywise square; \(e_{\rm orig}\) is the literal forward
origin, last in reverse chronology. The optional \(\eta\) occurs
only if the physical pair is \(1/2,1\). In particular before
that literal origin, \(Z\) is \(B\) on clock 2 and zero elsewhere.

Set \(P=X(X-1)(X-2)\), \(U=X^2(X-2)^2/4,\ G=BP(Y),\ V=NG\);
then the actual identities are
\[
 V=B U(Y)-(Y-2)g,\quad
 N(YG)=YV-NV,\quad
 T=(Y-2)(YB+4g),\quad NT=(Y-1)V-5NV.                           \tag{3}
\]
The earlier pivotal reads have \(B=g=0\) at first \(d\),
\(g=-B/4\ne0\) at the first nonzero \(g\) on half clock 1,
and \(g=B\ne0\) at the first nonzero \(g\) on clock 2.
Until the first exceptional doubled repeat the same two ratios
hold and every other nonzero clock has \(B=g=0\).
At that repeat the two local pairs \((B,g)\) at 2 become
independent. These facts apply also if the original second adjoint
shares the half clock or the double.

All \(B\)-reads outside the fixed labels and clock 2 are zero.
Indeed a nonfixed ordinary-score localization belongs to \(K\)
by neutrality. Off clock 2 its only possible component is \(d\)
on the original \(d\)-clock, where the first read gives \(v=-2d\).
Thus the corrected \(B\) is zero there too. Similarly, on the physical
origin fibre (physical reflected clock 1), the ordinary localized
score differs from its pinned literal-origin read by a row in \(K\).
Unless it is clock 2, the same first-\(d\) calculation removes
the \(d\) component in \(B\); if it is 2, \(G=0\) there anyway.
Consequently before the literal forward origin, \(G\) can be nonzero
only on the **four other interior fixed** clocks. Each of these four
has a nonzero individual \(G\) at some row: its fixed ordinary
pool is positive, the localized \(d\) has zero pool, and \(P\)
is nonzero (the doubled physical clock is never another interior
fixed node). None is the literal forward origin. Let \(a,b\) be
the first two *distinct* such labels in normalized coordinates.
Thus physical \(t,ta,tb\) are distinct interior Lobatto nodes.
No assertion about the numerical ordering of \(a,b\) is made.

At \(a\), the first nonzero \(G\) gives \(V=0\) by strictness.
In fact \(V\) remains zero through the first nonzero \(G\) at \(b\).
Here is the repeated-row argument needed for that stronger assertion.
The actual ordinary defect
\[
                     NT-BJ_T(Y),\qquad J_T=X^3/3-X^2
\]
lies in \(W\): its scalar input is \(Y(Y-2)v\); replacing \(v\)
by \(B\) adds only localized \(d\) and its true advance, and
\((Y-2)g\) costs at most four before the final advance.
Hence it has the form \(gQ_2(Y)+kZ+c d\).
At the first \(d\)-read the whole defect is zero by strictness
(earlier \(YB=g=0\)); \(Z=B=g=0\) there, so \(c=0\).

Through the first read at \(b\), all earlier nonzero \(G\)'s after
the first at \(a\) have label \(a\). If all previous \(V=0\), (3)
gives \(0=NV=(Y-a)V\) at the current read. Hence \(V=0\) unless
the current label is \(a\). At any repeated \(a\) we instead have
\(NT=(a-1)V\) and \(Z=0\). Equations (3) imply a fixed scalar
relation on \((B,g)\) there; its \(B\) coefficient is
\[
            J_T(a)-(a-1)U(a)
             =-a^3(3a^2-15a+20)/12\ne0 .
\]
It is the same relation already satisfied at the first \(a\),
where \(B,g\ne0\), \(V=0\). Its solution line is therefore the
same, so \(V=0\) at the repeat too, including if one of the reads
vanishes. This proves the induction on every physical index. By (3)
at both \(x=a,b\) we have
\[
                    g_x=\gamma(x)B_x,\qquad
                    \gamma(x)=x^2(x-2)/4,\qquad B_x\ne0.         \tag{4}
\]
In particular ghost coordinates at arbitrary numerical labels do not
create an intervening \(V\) or an extra scored input.

## 2. Determine the last quadratic before using it

The primitive of \(Y^4v\) has a genuine fifth-grade error. The
change \(v\) to \(B\) costs no additional grade in that error:
\(Y^4d\) is a scalar multiple of \(d\), so its advance is a multiple
of \(g\). By (2) the original physical identity has the form
\[
          N(Y^4 B)=Y^5 B/5+g S(Y)+k Z,\qquad \deg S\le2 .         \tag{5}
\]
The potential extra \(d\) coefficient is zero, exactly as above,
by evaluating at the first \(d\) before any preceding \(YB\) score.
At the first nonzero half-clock \(g\), all previous nonzero \(B\)
are at clock zero, so (5) gives \(S(1)=4/5\).

At the first doubled-clock \(g\) and at the first exceptional repeat,
write \(S_1,S_2\) for the incoming sums of ordinary \(B\) from the two
preceding nonzero clock labels. The earlier identities (1) at clock 2
give \(S_1+2S_2=2B+2g\) and \(g=B-3S_2\). Thus the unmodified
left of (5) at these two rows is
\[
             S_1+16S_2=(20/3)B-(8/3)g .
\]
These two local pairs \((B,g)\) are independent and \(Z=B\) at both
(the break precedes \(a,b\), not the literal origin). It follows that
\[
                       S(2)=-8/3,\qquad k=4/15 .                 \tag{6}
\]

At the first new \(a\), all preceding \(B\)-scores are at \(0,1,2\).
By (1) and (4) one obtains
\[
        S_1=a^2(a-1)B_a/3,\qquad S_2=a^2(a-1)B_a/12 .
\]
Therefore \(N(Y^4B)_a=S_1+16S_2=5a^2(a-1)B_a/3\). The last
coefficient needed to determine \(S\) is
\[
                  S(a)=
              -\frac{4(3a^3-25a+25)}{15(a-2)} .                 \tag{7}
\]
All divisions are by nonzero constants, the first new ordinary
\(B_a\), or the nonzero factors of \(\gamma(a)\) with \(a\ne0,2\).

## 3. An impossible third interior node

The quartic mark \(H_a=X(X-1)(X-2)(X-a)\) clears all previous
\(B\)-scores at the first new \(b\). Thus \(N[BH_a(Y)]_b=0\)
on the original strict physical row, even if many earlier scores
share a label. Use (1), (5)--(7) and divide there only by the
nonzero \(B_b\). The grade-five \(Z\) vanishes since \(b\ne2\)
and this is not the literal origin; (4) gives the multiplier on \(g\).
Exact interpolation at \(1,2,a\) and scalar expansion yield
\[
  0=\frac{b^2(a-b)(b-1)}{15(a-2)^2}\,
                            (2ab-5a-5b+12).
\]
The prefactor is nonzero. For the three original physical interior
nodes \(t,A=ta,B_*=tb\) we would therefore need
\[
                  2AB_*-5tA-5tB_*+12t^2=0.                     \tag{8}
\]
They are distinct roots of the original fixed
\(D=132X^5-330X^4+300X^3-120X^2+20X-1\).
At \(p=181,479,491\) this polynomial has five distinct roots and
its leading coefficient is a unit. At each prime, the product of
the left side of (8) over all 60 ordered distinct triples is
respectively \(133,44,125\) modulo that prime, and every individual
factor is nonzero. To justify the transfer, in the splitting field
the fixed roots are integral at any place above these primes
(\(132\) is a unit), and distinctness after reduction follows from
the distinct full root list. A zero for any actual ordered triple
would reduce to a zero in that exhaustively checked list.
No unknown tableau coefficient, local ratio or quadrature weight
is reduced. This contradicts (8) and proves the full neutral theorem.

The file contains a written proof plus an exact characteristic-zero
symbolic replay of the new primitive and three good-prime checks
of fixed algebraic data. It is not a new end-to-end Lean certificate.
The real unrestricted ERK12 interval remains **19--20**.

    sha256sum -c JOIN_INPUTS.sha256
    sha256sum -c SHA256SUMS
    set -o pipefail
    python -B check.py | diff -u check.expected.txt -
