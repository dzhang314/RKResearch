# Three opposite-tail clocks after genuine head loss

**Physical conclusion.** Let a characteristic-zero tableau of order at least eight have at most ten stages, lower-triangular \(A\) with common \(g\ne0\), and a nine-edge path of nonzero strict coefficients ending at a nonzero weight. Denote its original ten consecutive stages by \(p_0,\dots,p_9\). If the ordinary head at \(p_3\) is zero, put \((a,b,c)=(c_{p_4},c_{p_5},c_{p_6})\) and take \(t=c_{p_1}-g\). If instead the signed head at \(p_6\) is zero, put \((a,b,c)=(1-c_{p_5},1-c_{p_4},1-c_{p_3})\) and take \(t=1-g-c_{p_8}\). For each independent implication,
\[
 c=2b-a,\qquad (t=g\ \land\ a=2g)\ \lor\ (t=2g\ \land\ a=g).
\]
The three actual clocks form an arithmetic progression; its spacing need not be assumed nonzero. The two possible anchors make its first site repeat the opening clock at the first neighbour or the opening endpoint, respectively, in the specified orientation. The native public endpoint is **RKResearch.Certified.Graded.DepthNine.Frame.actual_opposite_grids**. There is no individual-weight or quadratic-defect detection hypothesis. This does not rule out a missing head, or give an unrestricted nine-edge exclusion.

## Why these are clocks rather than trial parameters

Use \(N=A-gI\) and ordinary clock marking \(C\). A lost head advances one endpoint support by one singleton, leaving exactly three original stage sites between the two supports. Inserting a mark centered at any of the three relevant clocks in its own position, using strict hops for the other two letters, gives zero. The original order conditions identify each such product with its paid scalar word read. Writing \(S\) for the unmarked two-hop read, one obtains three *undivided* equations: the one-mark reads in input-first order \(CNN,NCN,NNC\) equal \(aS,bS,cS\). When the signed head is lost the slots reverse order and each clock is complemented; the signed action is not ordinary multiplication by the original clocks.

The previously proved [genuine two-hop noncancellation](../sdirk-eight-nine-chain-joint-delay-impossible-native/README.md) supplies \(S\ne0\) under either loss. It uses the two original consecutive taps and live endpoint components, not a formal condition on free trial shifts. The formal scalar model at arbitrary shifts satisfies the second-difference identity: on polynomials, with \(J\) the Volterra integral, \(N=J-gI\) and \([C,J]=J^2\), whence \(C N^2-2N C N+N^2 C=0\). The Lean proof computes the same identity on an arbitrary continuation word. Only now is cancellation of \(S\) used to identify the arithmetic progression.

At a lost shift \(gx\), the [original shift theorem](../sdirk-eight-nine-chain-missing-shift-ratios-native/README.md) gives \(x=1\) or \(2\). The [paid one-sided monomial identities](../sdirk-eight-nine-chain-short-diagonal-cover-native/README.md) reduce the starting scalar column to a multiple of the monomial of degree \(2-x\). On it \(C=(3-x)J\) as a single application; equivalently the first mark gives \((3-x)(M+gS)\), where \(M\) is the genuine three-hop coupling. Physical loss gives \(M=0\), and the same genuine \(S\ne0\) yields the stated anchor. Neither a root of the opposite-shift polynomial nor any reconstruction of the matrix was used.

## Replay

The standard-library comparator independently contracts literal triangular matrices and reflected matrices in both slot positions, and checks the Volterra identities directly on ordinary polynomials. These comparison matrices are not asserted to satisfy order eight. The separate fresh Lean importer audits thirteen public statements.

~~~sh
python3 -B direct.py | cmp - direct-exact.txt
python3 -B replay.py plan --repo /path/to/RKResearch | cmp - closure.txt
python3 -B replay.py run --repo /path/to/RKResearch --lean "$LEAN436" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build /fresh/empty/output > native-actual.txt
cmp native-actual.txt native-exact.txt
~~~
