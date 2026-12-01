# A guarded nonsymmetric real root of four genuine chronology conditions

Use the moment-preserving even directions from the
[asymmetric ingress](../dirk14-seven-old-separated-zero-pair-asymmetric/README.md).
The original scalar hull is \(B(U)Z(U)\), where
\[
   Z(U)=U\prod_{s\in\{a,b,c_0,\delta\}}(U^2-s)
       +\epsilon_2 E_2(U^2)+\epsilon_3 E_3(U^2)+\epsilon_4 E_4(U^2).
\]
The \(E_j\) are the exact three even directions defined
there, and \(\delta\) still comes from the original odd
hull moment. Fix the following two **exact rationals**,
written in terminating decimal notation:
\[
       \epsilon_3=0.095181148284164671,\qquad
       \epsilon_4=-0.056067052794860052 .
\]
The unknowns are \(a,b,c_0,\epsilon_2\).

There is an isolated common real root of four
necessary chronology equations on this slice:
the two genuine clock-padded scalar actions,
the actual second-to-last ordinary \(h\) contact,
and the actual third-to-last cubic \(D_3\) contact.
They use the **unreflected, individually isolated**
proper clocks and true original weighted formulas of
the ingress, not a reflected-tail approximation.
The other ordinary scalar and early six-tail
chronology conditions are paid by their defining
moments and the live co-site formula.

## Physical order and guards

Use the sorted nine proper nodes indexed from zero.
Their original ordinary insertion order is
\(6,2,4,7,1,3,5,8,0\). It follows the two initial
raw zero helpers and the first active co-site member;
the opposite co-site member stays last.
The numbers below merely display the certified root:
\[
 (a,b,c_0,\epsilon_2)\simeq
 (0.2886910309719713125,\ 0.1499342219094277485,\
  0.3715226090073224313,\ -0.05154191407207161702).
\]
The interval replay verifies nine distinct real
simple isolators, strictly proper visible clocks,
pairwise visible gaps greater than \(1/125\) in
\(U\), every physical ordinary/old/helper comparison,
nonzero restore and co-site pivots, and each nonzero
visible cardinal weight with magnitude greater
than \(1/100\). The degree-two common-kernel
rank, the co-site cofactor, and both last-contact
divisors are also live. Neither helper is included
as a weighted cardinal site.

## Outward existence and scope

The evaluation uses complex-root routines **only as
seeds**. Exact real rational isolator endpoints
verify opposite hull signs, each isolator has a
nonzero derivative, and they are disjoint.
As there are nine, they exhaust the real proper
node polynomial. Their interval derivatives follow
from implicit differentiation of these same simple
roots. The defining scalar moment, co-site, and
weighted read formulas are then evaluated with those
actual nodes.

Five exact-rational-centred midpoint Newton steps
are followed by independent outward checks, not
used to infer existence by convergence. A fixed
invertible rational preconditioner gives centre shift
less than \(r/4\) and sup-norm contraction less
than \(1/4\) on the complete closed rational-centred
cube with \(r=10^{-32}\), using 384-bit Arb balls.
Its unique fixed point solves all four equations.

This certificate establishes genuine scalar and
necessary actual-contact geometry only. There is
no completed raw triangular matrix, no claim that
other independent adjoint or rooted conditions are
paid, and no ordinary order or width-bound update.

## Replay

Only new executable predecessor is the asymmetric
ingress (patch SHA-256
aa2dcb8af537a5439e97ac2770f3c574765d658529d3cc51ad5f903511e6ea6c).
Requires Python 3 and python-flint (Arb and Acb).

    sha256sum -c SHA256SUMS
    python3 -B root4.py | diff -u expected.txt -
