# The two actual third-level heads cannot both vanish on a nine-edge chain

Let an ordinary rooted-tree order-eight tableau over a characteristic-zero field be lower triangular, have common diagonal \(g\ne0\), and use at most ten original stages. Assume a nine-edge strict path ends at an individually nonzero output weight. Its ten consecutive original stages are indexed \(0,\ldots,9\). No positivity or condition on interior weights is assumed.

**Native conclusion.** For the true accelerated ordinary column \(H\) and signed row \(R\), at least one of \(H_3,\ R_6\) is nonzero. Moreover if the true three-hop sandwich \(RN^3H\) vanishes, then the two-hop sandwich \(RN^2H\) is nonzero. This rules out simultaneous loss, not loss of either one individually. The stronger [written both-head result](../sdirk-eight-depth-nine-delayed-head-single-rank-pencil/README.md) is separate. The theorem here does not exclude a nine-edge path.

The underlying statement is stronger with respect to trial shifts. On this same physical spine, for all independent trial shifts \(t,u\), the input \(H(t)\) cannot miss stages 0 through 4, the output \(R(u)\) cannot miss stages 5 through 9, and it is impossible that \(H(t)\) misses 0 through 3 while \(R(u)\) misses 6 through 9. For the actual openings, the [original graph and order transfer](../sdirk-eight-nine-chain-delayed-pencils-native/README.md) already puts \(H\) on stages 3 and later and \(R\) on stages 6 and earlier.

## Why the two leading entries cannot both be lost

1. First suppose \(H(t)\) were supported on stages 5 and later. Apply five paid letters with any of the first four strict hops replaced by a clock centered at its successive singleton stage 5, 6, 7 or 8. In either case the support advances once at every slot; every such output therefore vanishes. These are precisely the five-slot scalar conditions excluded by the [original one-ended obstruction](../sdirk-eight-depth-eight-one-ended-loss-impossible-native/README.md). On the other side use the reflected clock, start with the literal original output vector \(b\) and reverse the same five slots. The corresponding signed head cannot end at 4 or earlier either. No depth-eight placement is assumed here.
2. Suppose \(H(t)\) starts at 4 and \(R(u)\) ends at 5, allowing either boundary component initially to be zero. Step 1 makes \(H(t)_4\) and \(R(u)_5\) nonzero. Hence the one-hop read \(W(N)=R(u)_5N_{54}H(t)_4\) is nonzero.
3. But the original supports make \(W(N^2), W(N^3), W(NCN), W(CNN)\) zero: each word has at least two strict hops, and arbitrary clock marks preserve support. Words here are written **input to output**. All are paid because the two accelerated heads cost two each and the middle word costs at most three. On those scalar readings only, \(N\) acts by \(J-gI\), where \(Jf(x)=\int_0^x f(t)\,dt\), and \(C\) by multiplication by \(x\). The scalar relation \(CJ-JC=J^2\) therefore gives
\[
 W(NCN)-W(CNN)=W(N^3)+2gW(N^2)+g^2W(N).
\]
The physical matrix \(C N-N C\) is **not** equated to \((N+gI)^2\). Only the admissible original scalar readings are transferred. Since \(g\ne0\), step 3 contradicts step 2, even for independent trial shifts.
4. For the actual headings the three-hop coupling is \(R_6N_{65}N_{54}N_{43}H_3\). If it vanishes, exactly one of the two endpoint coordinates is zero. By step 1 the next coordinate of that head is nonzero. The two-hop coupling now has precisely one surviving consecutive product, on stages 4,5,6 or 3,4,5. Both taps and both factors are nonzero.

The fresh consumer imports ten endpoints, including the common actual statement \(\texttt{original_no_joint_delay}\). The arithmetic comparator independently integrates two profile polynomials, tests the operator on individual monomials, and checks both orientations on actual matrix fixtures, not asserted to have order eight. Fixtures with both heads delayed fail at least one of the two necessary physical conditions.
~~~
python3 -B direct.py | cmp - direct-exact.txt
python3 -B replay.py plan --repo /path/to/RKResearch | cmp - closure.txt
python3 -B replay.py run --repo /path/to/RKResearch --lean "$LEAN436" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build /fresh/empty/output > native-actual.txt
cmp native-actual.txt native-exact.txt
~~~
