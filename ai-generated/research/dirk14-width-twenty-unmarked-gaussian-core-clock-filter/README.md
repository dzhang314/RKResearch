# The surviving rank-four Gaussian adjoint core needs three or four physical clocks

**Scoped necessary conditions.** In the original real 20-stage ordinary lower triangular order-14 rank \((e_6,e_7,e_{11})=(13,14,19)\), consider the surviving invariant adjoint core of dimension four in \(M_6=\operatorname{Ann}E_7\). Its actual numerical clock support has size \(k'\in\{3,4\}\). The actual line \(M_2=\operatorname{Ann}E_{11}\) cannot have support size three. If \(k'=3\), the first retained Gaussian-weight live clock after the causal projection below is not a core clock, and at least one core clock lies strictly between zero and that clock in reflected numerical coordinates. These are necessary conditions for the specified rank, not a smaller-width existence result or an unrestricted exclusion.

The [previous core coupling theorem](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md) proves the ordinary numerical pools are the seven fixed Gauss weights, that all raw weights at a non-Gauss clock lie in its local invariant core, and that the core is exactly \(U=M_5\). The first five original scalar adjoint defects therefore lie in \(U\). The original ordinary double gain is \(E_7\to E_8\), or equivalently the double adjoint gain is \(M_5\to M_6\).

## 1. Exact polynomial reads at two actual projected physical pivots

Use reflected physical indices, \(v=b\), \(Y=I-C\), and \(N=A^{\mathsf T}\) with indices reversed. Causally project off the local invariant subspaces of \(U\) by their earliest same-clock pivots, as in the weighted core lemma. Let \(\pi,E,Q=I-E\pi\) be reduction, zero reinsertion and core projection, and use \(v'=\pi v,N'=\pi NE,Y'\) on retained rows. Because the full raw scalar covector outside the Gaussian mesh already lies in the local invariant core, \(v'\) is physically zero outside that mesh. Its numerical pools on the seven Gauss labels are unchanged because the quotient corrections sum to zero separately at each clock.

Let \(G\) be the monic product of distinct reflected clocks supporting \(U\) (one factor per label). For any polynomial \(P\) of degree at most four divisible by \(G\), the identity \(Q(vP)=0\) holds since \(Q\) commutes with the diagonal clock and is supported on those core labels. The genuine scalar error in \(N(vP)-vJP\) is in \(M_5=U\). Therefore the exact projected read is
\[
                         N'(v'P)=v'JP
]
for this entire polynomial subspace; there is no signed head residual in this read.

Let \(a,b\) be the first two distinct live scalar clocks in the actual retained chronology (not sorted by numerical size). They exist because all seven pools are positive; both are strictly positive. At the first witness, all preceding entries of \(v'\) are zero. Choosing \(P=(x-a)Gq\) of degree at most four, triangularity and the zero input at that witness imply
\[
                       \int_0^a (x-a)G(x) q(x)\,dx=0 .
\]
At the second witness, choosing a degree-at-most-four polynomial divisible by \(G\) with zeros at both \(a,b\) similarly forces its primitive at \(b\) to vanish even when the physical scalar row appears after other rows of clock \(a\).

If \(k'\le1\), use \(q=G\) in the first read. The integrand is \((x-a)G(x)^2\), strictly negative somewhere and nonpositive on \([0,a]\), contradiction. If \(k'=2\), the first read allows all \(q\) of degree at most one. The monic polynomial \(G\) is therefore the unique rescaled degree-two orthogonal polynomial for weight \(a-x\) on \([0,a]\):
\[
                       G(x)=x^2-4ax/5+a^2/10 .
\]
Now the polynomial \(P=G(x)(x-a)(x-b)\) is available for the second primitive. With \(r=b/a\), its integral equals
\[
                a^5\int_0^r (t^2-4t/5+1/10)(t-1)(t-r)\,dt
                      =-a^5 r^2(r-1)^3/20\ne0 .
\]
This excludes \(k'=2\) without a fixed-node enumeration or a sign condition on raw weights.

If \(k'=3\) and \(a\) itself is a core clock, write \(G=(x-a)G_2\). The available first primitive reads for \(G\) and \(xG\) give the same two orthogonality tests for the monic \(G_2\), so \(G_2=x^2-4ax/5+a^2/10\). Then the second available polynomial \((x-b)G\) has the same nonzero primitive just computed. Thus \(a\) is not a core clock in the three-label case. The first read with \(q=1\) for this case forces \(G\) to change sign on \((0,a)\), hence at least one actual core clock is there.

All these arguments use the quotient as a linear clock/adjoint test. No smaller tableau or projected rank moment is assumed beyond the explicit identities.

## 2. The earliest signed line cannot use three labels

If a generator of the actual \(M_2\) line had exactly three numerical support labels, its first two clock multiples would span the invariant full three-dimensional \(M_4\) by Vandermonde, since the only double gain is at \(M_5\to M_6\). But the next true gain from \(M_4\) to \(M_5\) is one, contrary to the outgoing signed two-detector bound. Hence at three core clocks this line uses at most two, while at four core clocks its remaining possibilities are one, two, or four. This statement is about numerical support, not the count or sign of physical entries.

## Replay

The separate exact modes check the first two moment equations for the rescaled quadratic and their nonzero second-pivot integral, and pin the already verified rank/core theorem. No new whole-tableau Lean theorem is claimed.
