# The complete two/three late-surplus chart has at most two independent abscissae

**Theorem.** Consider the real nineteen-stage, order-twelve ERK
late-surplus full-spread one-adjoint-escape chart with head
lengths \((2,3)\). For each fixed ordered pair \((c_2,c_{12})\),
only finitely many **full original nineteen-component clock vectors**
\((c_1,\ldots,c_{19})\) can occur. Every other clock is algebraic
over \(\mathbb Q(c_2,c_{12})\). The real semialgebraic set of
these vectors therefore has dimension at most two. There is **no**
marker coprimality or activity restriction, no generic-rank
hypothesis, and no exclusion of fixed measured nodes.

This is a finite-parameter reduction, not a calculation of the
finite fibres, an existence assertion, or a bound on the
dimension of the full coefficient tableau. It does not settle
whether nineteen stages suffice.

## 1. Reduce to the remaining two measured labels

The [finite eleventh clock theorem](../erk12-late-surplus-two-three-finite-eleventh/README.md)
already gives finite real-algebraic possibilities for \(c_3,\ldots,c_{11}\).
The [physical chronology](../erk12-late-surplus-two-three-rigid-final-seven/README.md)
puts the reverse half \(u\) at 17, its double \(v=2u-1\) at both
16 and 15, and the first two new measured scores \(a,b\) at
14 and 13, respectively. All four numerical labels are distinct
and belong to the nonterminal clean hull.

For the coprime marker the [finite quartic interpolation proof](../erk12-late-surplus-two-three-coprime-two-free-clocks/README.md)
already handles all rank defects. Suppose, then, the marker
has a shared root \(\xi\). The rigid census makes every clean
label outside \(u,v,a,b\) a clean at stage 12 or earlier. Its
monic hull \(E\) is chosen from a finite collection for the
fixed earlier clocks. For each such \(E\) the [shared half theorem](../erk12-late-surplus-two-three-shared-finite-half/README.md)
gives at most 41 algebraic values of \(u\); \(v=2u-1\) follows.
We must show that even an exceptional such half, where the
previous interpolation determinant vanishes or either marked
label is itself fixed, cannot leave a continuous family of \(a,b\).

## 2. Five interpolation points determine a ratio of quadratics exactly

Fix the actual \(E,u,v\). Put \(P(X)=(X-a)(X-b)\). At each of the
five fixed nodes \(j\in Z(F)\setminus\{\xi\}\), the homogeneous
Cauchy equation on the two polynomials \(P,T_*\), now both of
degree at most two, is
\[
 L(j) E(j)(j-u)(j-v)P(j)+Q_*(j)^{2-\varepsilon}T_*(j)=0,
\]
where \(\varepsilon=1\) for an active shared root and zero otherwise.
Its second coefficient is nonzero at **every** one of these five
nodes. Consequently, for any two solutions \((P_1,T_1),(P_2,T_2)\),
\[
                       P_1 T_2-P_2 T_1\equiv0.
\]
Indeed the degree is at most four and the five distinct fixed nodes
are roots. This includes a node where \(j-u,j-v\), or \(E(j)\)
vanishes; no equality was divided by one of those factors.

These are linear equations over the fixed algebraic data. If an
actual solution exists, choose a nonzero solution there by linear
algebra. No nonzero solution has \(P=0\), since then \(T\) vanishes
at five points. The equality above also precludes \(T=0\) in a
nonzero solution if an actual \(T_*\ne0\) exists. Reduce the common
ratio \(T/P\) to \(T_0/P_0\) with coprime numerator and **monic**
denominator. Every admissible pair has the exact factorization
\[
                     P=P_0 V,\qquad T_*=T_0 V
\]
for a monic \(V\); this is ordinary coprime polynomial division.
In particular any possible extra root of \(P\), beyond the
known roots of \(P_0\), is also a root of \(T_*\).

Suppose such an extra root \(j\in\{a,b\}\) is not a fixed node.
Away from \(Z(F)\), the nonterminal ordinary Cauchy row
\(L/F+T_*Q_*^{2-\varepsilon}/(F H)\), with simple clean hull \(H\),
has zero residue at \(j\) since \(T_*(j)=0\).
But the true [pooled-score laws off the shared root](../erk12-late-surplus-two-three-shared-clean-pools/README.md#3-an-active-shared-root-needs-two-genuinely-different-clean-measurements)
give \(B_{(j)}=B_i\ne0\) at exactly these newly measured labels;
the ordinary and compensated rows have the same pool.
This is a contradiction. If \(j\) is the active shared root,
this individual pooled law need not hold there, but the label
is already one of the six fixed nodes, as required.

Thus \(V\) has degree \(2-\deg P_0\), and all its roots belong
to the six-element fixed set \(Z(F)\). They are distinct because
the physical \(a,b\) are distinct. There are at most
\(\max_{k=0,1,2}\binom6k=15\) possible root sets, or at most
**30 ordered pairs** \(a,b\) for each earlier choice and eligible
half. For example, even a half and double which are common roots
of an entire quartic interpolation plane do not produce a freely
moving pair of new clock labels. This proof uses only the
quadratic degree and the genuine nonzero ordinary measurements
at nonfixed \(a,b\); it is independent of the previous half
determinant.

Finally physical 18 carries a nonzero clock-local defect with zero
sum on its original forward status (each dirty status separately,
and the cleans after their removal); its terminal coordinate is
zero. Its clock therefore repeats an earlier stage among 1–17.
The terminal 19 is fixed at one. This proves finiteness of all
nineteen *original* clocks for the prescribed \(c_2,c_{12}\).
The finite-fibre dimension bound follows by real semialgebraic
projection. The theorem is a written chart result, not a new
unrestricted stage bound or a native Lean theorem.
