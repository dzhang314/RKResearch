# The quiet complementary first positive honest stage is physical ten

**Result.** In the real fixed literal quiet complementary rank-seventeen
chart, the first positive honest stage must be actual **10**.
In addition to the earlier adjacent and first-at-twelve exits,
this removes \((11,13,14)\) and \((11,13,15)\).
The same transfer forces the actual first tap \(A_{11,10}\ne0\)
in \((10,13,14),(10,13,15),(10,14,15)\).
This is a physical restriction in the quiet chart, not a new
unrestricted stage lower bound.

## 1. Exact statement with a single shared two-dimensional mark

Use the actual re-anchored chart, true \(P\in E_6\) for the honest
\(p\)-indicator, fixed remaining honest clock set \(\mathcal H\),
and notation of the
[two-late-tap proof](../erk12-nineteen-quiet-complementary-two-late-taps/README.md).
That proof generalizes to the following literal hypotheses:

1. There are two specified actual rough rows with distinct clocks
   \(\rho,\tau\), both after the first positive honest \(p\).
   The \(\rho\) row is before each of the four later honest rows
   and before the \(\tau\) row. The \(\tau\) row is the last
   rough row, but may be anywhere relative to those four honest
   rows. Every other rough row is before \(\rho\).
2. All genuine rough \(AP\)-reads outside those two specified
   actual rows are zero. Neither individual \(AP\)-read at
   \(\rho,\tau\) is assumed nonzero.
3. Both rough rows have their actual nonzero \(s\)-read and
   their labels differ from the four later honest labels.
   The heads and early missed-root result pay these hypotheses
   in the applications below. No restriction at clocks 0 and 1
   is added.

As before the Cauchy numerator is \(N=\xi n\) of degree at most
two with denominator \(G_p(X)(X-\rho)(X-\tau)\).
The actual \(s\)-pools on \(\mathcal H\) satisfy
\(s_{i_z}/\xi=1/[(z-\rho)(z-\tau)G_p'(z)U_1(z)/n(z)]\);
the nonzero honest residues give \(n(z)\ne0\).
Keep \(t_z=(z-\rho)(z-\tau)/n(z)\) and the same fixed
four-by-four matrix \(\mathsf M\). No unknown actual rough
clock or silent stage is removed from the tableau.

In contrast to the consecutive proof, use **only**
\(\phi(X)=(X-\tau)\psi(X),\ \psi\in P_1\), at **both**
raw columns. These rows are paid since \(\deg\phi\le2\).
There are no other raw successors of any of the four honest
columns: the \(\rho\)-row and all preceding roughs are earlier.
Any remaining raw successor is the literal \(\tau\), killed by
the very same mark. Likewise at the two actual rough columns
\(\rho,\tau\) the only potential later rough is \(\tau\),
and it is killed. The strict possible 18 term is zero by
the existing \(s_{18}=s_{19}=0\) and \(h_{18}\ne0\).

Therefore the true \(s\phi(C)A=sV_\phi(C)\), \(\deg V_\phi\le3\),
interpolates at the four original honest columns with no omitted
raw contribution. At a raw column \(r\), an honest receiver
physically **before** \(r\) has exactly zero actual tap by
strictness. Its matching cubic comparison also reads zero
there: the earlier \(i_p\) has zero in the column as well,
and the actual \(s_{i_r}\ne0\).
Thus the same cubic cancellation works on **all four** honest
receiver indices, not just the proper successors. As in the
two-late-tap proof, for either \(r=\rho,\tau\) it gives
\[
 \sum_{k\in\mathcal H} \frac{(k-\tau)\psi(k)}{H'(k)}
           \frac{\bigl(\mathsf M(t_z/(z-r))_z\bigr)_k}{t_k}=0
                                      \qquad(\psi\in P_1).
\]
Writing \(w_z=1/n(z)\) and \(u=(D_{\mathcal H}-\rho I)w\),
the prefactor \((k-\tau)/t_k\) is exactly \(1/u_k\).
Every such degree-one barycentric kernel therefore puts
\(\mathsf M(D_{\mathcal H}-r I)w\) in
\(\operatorname{span}\{u,D_{\mathcal H}u\}\), for
**both** choices \(r=\rho,\tau\).
Their difference puts \(\mathsf M w\) in that same space,
and then \(\mathsf M D_{\mathcal H}w\) as well.
The stronger constant-fit assertion of the consecutive version
at the very last rough column was not needed.

The four numerator cases are now **identical** to those of
the two-late-tap proof. In particular multiplying the two
image rows by \(n(k)\) gives quadratic tables in \(k\) with
a common actual root \(\rho\). This meets the exact already
checked constant, linear, singular repeated-root, or distinct
two-cycle gates as appropriate. It therefore contradicts
the same fixed polynomial arithmetic. No new modular
computation or assumption on the numerical order of the fixed
honest clocks is required.

## 2. Literal applications and remaining scope

The previous exact first and third cuts give first at 10–12
and third at 14 or 15. The first-at-twelve possibilities were
already all removed by the
[last-rough proof](../erk12-nineteen-quiet-complementary-last-raw-first-tap/README.md).
With first at 11, the two second-at-twelve cases were removed by
the [two-mid and two-late proofs](../erk12-nineteen-quiet-complementary-two-mid-rough/README.md).
For the remaining possibilities the literal \(\rho\)-row is
old12, and the last rough \(\tau\)-row is:
* old15 at \((11,13,14)\);
* old14 at \((11,13,15)\);
* old13 at \((11,14,15)\).

In each case \(\rho\) precedes all four later honest rows
and \(\tau\) is the sole possible rough successor of their
earliest. The only two rough rows after \(p\) are these two,
so the support premise is automatic, even for a silent tap.
This exhausts first at eleven.

With first at ten and second at least 13, the same placements
of old12 and \(\tau\) apply, with the extra early rough old11.
If \(A_{11,10}=0\), then the actual rough \(AP\)-read there is
zero since any extra honest \(p\)-peer is only at18, and the
just-proved exclusion applies. Thus that literal tap is
nonzero in all three stated cases.

The exact remaining position triples in this quiet scope are
\[
       (10,12,14),\ (10,12,15),\ (10,13,14),\
       (10,13,15),\ (10,14,15).
\]
The first two do **not** transfer: each has two actual rough
successors of its second honest \(a\), so the paid family that
kills only \(\tau\) need not cancel the other one in the
honest interpolation. The last three have the new nonzero
old11-tap requirement, so their true Cauchy numerator need
not be confined to degree two with the specified two poles.
Neither remaining obstacle is assumed away here.
