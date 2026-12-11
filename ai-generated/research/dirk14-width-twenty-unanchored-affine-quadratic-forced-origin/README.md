# The unanchored affine–quadratic primitive bank forces a numerical zero row

**Universal numerical theorem.** Let a real triangular numerical array \(T,\beta,W,X\) have scalar degree-thirteen exact moments under a linear functional, and the genuine **unanchored** primitive laws
\[
\begin{array}{c|cc}
 \deg p\le&4&5\\\hline
 T(\beta p)-\beta Jp\text{ belongs to}&W\mathcal P_1&W\mathcal P_2
\end{array}
\qquad TW\in W\mathcal P_1,\quad T(XW)\in W\mathcal P_2,
                      \qquad Jp(x)=\int_0^xp(t)\,dt .
\tag{1}
\]
After causal local pair reconstruction there necessarily exists an actual numerical zero row at clock zero, with nonzero scalar base and zero head. If, in addition, the scalar degree-six and quadratic-mark primitive errors belong to
\[
                       W\mathcal P_3+\mathbb R\beta L(X)
\]
for a fixed scalar polynomial \(L\) with \(L(0)\ne0\), and the marked moments vanish through degree six, the entire bank is impossible. No fixed mesh, nonnegative coefficient, or original RK origin assumption is needed.

**Original-tableau consequence.** In any of the full-eleven real width-twenty terminal-marked order-fourteen rank windows with \(e_6=13,e_7=15\), forward invariant-core rank three is impossible if \(U_f\subset F_4\). This consequence is independent of reverse core rank, numerical head pools, or C(2). It is not a new unrestricted stage bound: other forward low-rank allocations remain.

## 1. Actual compression and used prefix results

The numerical proof in §§2--5 of the [unanchored no-zero primitive theorem](../dirk14-width-twenty-marked-full-eleven-m6-two-reverse-core-zero-complete/README.md) shows that (1) is impossible if no base-live zero exists. We refine its chronological proof to force a zero row, rather than just a zero label. Keep the exact primitive laws (1), actual lower triangularity and scalar exact moments; they supply at least seven distinct nonzero base-live labels by the positive scalar integral against \(x\prod(x-\xi)^2\).

At each clock retain the earliest independent numerical pairs \((\beta_i,W_i)\), reconstructing every dependent pair linearly from earlier pairs at that clock. This is a causal clock-commuting linear reconstruction: every scalar/marked input and actual output in (1), including the unanchored scalar constant, is fixed by it. The compressed matrix remains triangular. There are at most two independent pairs at each clock, including zero, and every retained zero-base row has live head. No additional zero-clock compression is made here, since the unanchored scalar base may be live at zero.

As in the cited unanchored proof the actual commutator \(K=XT-TX-T^2\) satisfies
\[
\begin{aligned}
 K(\beta p-WR)&\in W\mathcal P_2
                     &&(\deg p\le4,\ R\text{ constant}),\\
 K(\beta p)&\in W\mathcal P_1
       &&\bigl(\deg p\le3,\ T(\beta p)-\beta Jp\in\mathbb RW\bigr).
\end{aligned}
\tag{2}
\]
These follow directly from (1) and \(xJp-J(xp)-J^2p=0\). Enough earlier distinct live-head zeros of the multiplier force it identically zero; at a first nonzero input entry its value is minus the squared actual diagonal times that entry.

Recall precisely the earlier proof's prefix facts, when no base-live zero has yet occurred. The unanchored \(V_2\mathcal P_2\) degree-four family, where \(V_2=(x-a)(x-b)\) on the first two distinct proper labels, has two independent primitive evaluations and affine head error. Through every prefix before the third proper label and any base-live zero its inputs/outputs vanish, so no extra head-only row or independent repeat occurs there; the first two proper heads are live. Through every prefix before the fourth proper and any base-live zero, \(V_3\mathcal P_2\) degree-five, \(V_3=(x-a)(x-b)(x-c)\), similarly has three independent primitive evaluations and quadratic error: the first three heads live, no extras in that prefix. Independence uses the origin root of the primitive and its double roots at the respective proper labels.

If the first four actual rows are four distinct nonzero proper labels \(a,b,c,d\), the fourth is explicit by \(K(\beta V_3)\), which vanishes at the first three live heads. Section 3 of the cited proof excludes an explicit third (even if the fourth head is dead), by the genuine unanchored divided-difference moment equations on degrees zero through four/five. This used only the first four rows. Thus the third is implicit, and the constant-primitive cut on \(V_2\mathcal P_1\) makes \(V_3\) a genuine constant-error input. Its outputs vanish through the fourth, giving
\[
                           JV_3(x_i)=H w_i\quad(1\le i\le4),
                           \qquad w_i=W_i/\beta_i,\quad H\ne0 .
\tag{4}
\]
The fourth-kernel argument in that proof, using the degree-four/constant-mark parameter space zero through the first three with the fourth explicit, yields
\[
                               w_i=k x_i V_4'(x_i)\quad(i=1,2,3),
                       \qquad V_4=(x-d)V_3,\quad k\ne0 .
\tag{5}
\]
Its dimension count uses only those first four proper rows. No fifth-row status has been invoked in (4)--(5).

For a fifth nonzero proper row or a fifth extra not a base-live zero, the earlier proof's next arguments apply until the next base-live zero: the fifth is explicit by (2), and the degree-five/affine-mark parameter space zero on the first four has a one-dimensional primitive kernel \(xV_5\) in the fresh proper case, or the full two-dimensional kernel \(xV_4\mathcal P_1\) in the extra case. This gives (5) also at the fourth, hence its head live, and
\[
 JV_3=xV_4'/16,qquad
 V_3=x^3-9dx^2/7+3d^2x/7-d^3/35 .
\tag{6}
\]
The actual affine/quadratic opposite error multipliers of scalar \(V_4,xV_4\), by their zero outputs through the fifth and the four initial head ratios, are respectively \(H L_1,H L_2\), with
\[
\begin{gathered}
        L_1=16(x-d)/15,qquad L_2=4(x-d)(15x-d)/45,\\
          L_1 J(xV_4)-L_2 JV_4=-4x(x-d)^3V_3/45 .
\end{gathered}
\tag{7}
\]
These exact polynomial identities are independently checked in that pinned endpoint. As proved there, any new fifth proper label is impossible by (7); any fifth extra must be the independent same-clock peer at \(d\). Then any sixth extra is impossible from the affine root \(d\) (third local pair), and any new sixth proper is explicit by \(K(\beta V_4)\) and violates the same factorization. All these previous conclusions are local prefix statements: they use no assumption about a base-live zero occurring after the prefix in question.

## 2. The first possible base-live zero is a zero row

A base-live zero must exist by the preceding no-zero endpoint. Let \(j\) be its earliest retained row. We use only actual rows at or before it and the proper labels specified in each case.

**Before the third distinct nonzero proper debut.** Let \(a,b\) denote the first two proper labels, possibly after this zero. Use the anchored degree-four two-detector family \(x(x-a)(x-b)\mathcal P_1\) through the strict third proper prefix. Every input and output vanishes there even at a base-live zero (the family is anchored), and the two primitive values have rank two by three double roots in degree at most five. The error is affine, so no headed extra, headed base-live zero or independent proper repeat in this prefix is possible (each forces an additional root and drops the rank). Every retained base-live zero there therefore has zero head and cannot have an independent zero-clock peer. At the first such zero, all preceding rows consist of at most two distinct nonzero proper labels, with nonzero bases. Its unanchored scalar reads on \(\mathcal P_4\) are exact and zero, since its own clock and head are zero. Vandermonde on those earlier labels and its own zero label kills every tap, including its diagonal. This is an actual numerical zero row.

**After the third proper debut but before the fourth.** There is no earlier base-live zero, so the initial prefix argument with \(V_3\mathcal P_2\), before \(j\), proves the first three rows are precisely the three distinct nonzero proper live-head representatives, with no extras. Thus \(j\) is the next retained row. The input \(\beta V_3\) first becomes nonzero at \(j\), since \(V_3(0)\ne0\) and its base is nonzero. Its quadratic commutator is identically zero by the first three live heads, hence the zero-clock diagonal is zero. Therefore the outputs of the whole unanchored \(V_3\mathcal P_2\) family vanish through \(j\) as well (earlier inputs zero and its diagonal zero). Their three independent primitive values at the earlier proper labels fit quadratic marks. If the head at \(j\) were nonzero, all those multipliers would have the origin root, contradicting rank three. Its head is zero. The exact unanchored scalar reads through degree four now make its row zero by Vandermonde on those three distinct proper labels and the origin.

**The fifth retained row.** If the first base-live zero is after the fourth proper debut, the first four retained rows are the uninterrupted nonzero proper prefix described in §1. Suppose \(j=5\). The scalar input \(\beta V_4\) first becomes nonzero at this row, because \(V_4(0)\ne0\), so (2) and the first three live heads prove its diagonal zero. If its head is already zero, exact unanchored scalar reads through degree four give the rowzero by Vandermonde on the four earlier proper labels and its own origin.

If its head were nonzero, use the same degree-five/affine-mark parameter family as in §1, with zero inputs on the first four proper rows. Every output now vanishes through \(j\) even though its input there need not vanish (the diagonal is zero). Its primitive value at the origin is zero; thus the quadratic head multiplier has the origin root. The same dimension-four parameter space, scalar injection, and rank-at-most-two primitive evaluations on the first four proper rows give its full two-dimensional scalar kernel \(xV_4\mathcal P_1\). Hence exactly the extra-case proof in §1 gives (5) at the fourth as well, and (6)--(7). The scalar inputs \(V_4,xV_4\) have zero outputs through \(j\), with origin primitive values zero. Their affine opposite error multiplier is \(H L_1\) by (7), with \(H\ne0\) and \(L_1(0)=-16d/15\ne0\). This contradicts the nonzero head at \(j\). Therefore its head is zero, and its row is zero as already proved.

**The sixth or later retained row.** If the first base-live zero occurs after the fifth retained row, all arguments in §1 through that fifth row apply, since they used no later rows. They force the fifth to be the independent same-clock peer of the explicit fourth at \(d\), and the same multipliers (7). Any sixth retained row that is not a base-live zero is impossible as in §1 (fresh proper or extra). Thus \(j=6\). The scalar \(\beta V_4\) first has nonzero input there, with identical-zero quadratic commutator, so the sixth diagonal is zero. Its output zero and origin primitive now again give head zero by \(H L_1(0)\ne0\).

This row is supported on the first five and itself. Its scalar primitive outputs are exactly zero on every unanchored scalar polynomial through degree four. Those inputs distinguish the five distinct labels \(a,b,c,d,0\) by Vandermonde; hence the scalar-weighted sum of its taps is zero on every such label. At its own origin and at the first three singleton labels the scalar bases are nonzero, so all those individual taps vanish. At the sole repeated label \(d\), the two taps have zero scalar-weighted sum; they also have zero head-weighted sum by the actual \(TW\) read (zero output at its own zero head). The two local pairs are independent, so both taps vanish. This makes the entire row zero.

These placements exhaust the earliest retained base-live zero (a later one is impossible already at the sixth). We have proved the universal actual numerical zero-row theorem.

## 3. The possible scalar extra line cannot survive this row

Suppose additionally that genuine degree-six scalar and quadratic-mark primitive errors lie in
\[
                   W\mathcal P_3+\mathbb R\beta L(X),
                               \qquad L(0)\ne0 .
\]
For marked inputs this means \(T(X^2W)\) has the indicated cap; the lower marked laws remain (1). Evaluate every such primitive identity at the actual zero row just proved. Its base is nonzero, clock and head zero, and its primitive scalar value is zero. Thus every coefficient on the extra scalar line vanishes. The genuine numerical bank is now scalar through degree five quadratic, degree six cubic, marked \(W\mathcal P_1\) advancing to \(W\mathcal P_2\) and \(W\mathcal P_2\) to \(W\mathcal P_3\). By the [universal quadratic-to-cubic M5 proof](../dirk14-width-twenty-marked-full-eleven-m5-two-reverse-core-complete/README.md) it is impossible. That proof uses the exact scalar and zero marked polynomial moments only through a fixed linear functional and reconstructs any pointwise contradiction to the pre-compression array. The same transfer applies here: before any pair compression the given scalar/mark moments are exact, and the compressed tests are fixed by that causal reconstruction. In particular the proof does not require the functional to be the uniform coordinate sum.

## 4. Original full-eleven forward rank three cannot have its whole core in grade four

For the original real width-twenty terminal-marked full-eleven rank window with \(e_6=13,e_7=15\), use the common high forward proof in §1 of the [corefree eight-label zero-pool theorem](../dirk14-width-twenty-marked-full-eleven-m5-m6-corefree-eight-zero-complete/README.md). That high proof uses only the actual terminal mark, the two ranks, and ordinary scalar exactness, not its zero-pool or reverse-corefree hypothesis. It earns \(f_6=6\), terminal-zero \(G_7=F_6+CF_6\) of rank seven, \(F_7=G_7+\delta\mathbb RL_7(\mathbf c)\) with \(\delta\in\{0,1\}\), and the actual one-exit geometry. At forward invariant rank \(z=3\) it gives the exact bands
\[
               F_6=U_f+h\mathcal P_2,qquad G_7=U_f+h\mathcal P_3,
                \quad F_4\subset U_f+\mathbb Rh,\quad
                              F_5\subset U_f+h\mathcal P_1 .
\]
Suppose \(U_f\subset F_4\). There are two actual ranks.

If \(f_4=4\), then \(F_4=U_f+\mathbb Rh\) and strict growth and cap give \(F_5=U_f+h\mathcal P_1\). Choose the true grade-four head lift. Causal projection along \(U_f\) gives precisely (1): the scalar degree-four error and all omitted advances are in the affine \(F_5\) band, degree-five scalar error and the linear mark advance in \(F_6\) are quadratic. The true degree-six and quadratic-mark advances into \(F_7\) lie in the cubic head band plus at most \(\mathbb R\beta L_7\). Here \(L_7(0)\ne0\). Scalar moments through thirteen and zero marked moments through six transfer to the fixed projected ordinary weight functional (clock-local pure elimination). By §§1--3 this is impossible.

If \(f_4=3\), then \(F_4=U_f\) is invariant. Its genuine outgoing two-detector pure increase is at least two (the degree-four family \(x(x-a)(x-b)\mathcal P_1\) after its local projection). Consequently \(f_5=5\), \(F_5=U_f+h\mathcal P_1\). The full degree-five quadratic and degree-six cubic-plus-line scalar/marked bank is earned, although the constant mark need not have affine primitive. If C(2) holds the literal first row is zero at zero, so \(\delta=0\) by the pure first-row value; the universal M5 bank already contradicts it. Otherwise \(f_3\ge2\), and strict growth with \(f_4=3\) gives \(f_3=2\). The scalar degree-at-most-three true primitive discrepancies all die on projection along \(U_f\); its omitted advance image has rank at most one because \(AF_3\subset F_4=U_f\). The rank-one unanchored origin detector (use \((x-a)(x-b)\mathcal P_1\) before the second proper debut) forces a base-live zero in that prefix. The anchored degree-four two-detector family \(x(x-a)(x-b)\mathcal P_1\) with affine scalar degree-four error now rules out every headed zero, extra or independent repeat there, just as in the first case of §2. Vandermonde makes this numerical origin a zero row. Its evaluation kills the extra scalar \(L_7\) line for all degree-six scalar and quadratic-mark inputs, because \(L_7(0)\ne0\). Again the full universal M5 bank is impossible.

This excludes every full fourth at forward invariant rank three, without a reverse-pool or lower signed-band premise. Other invariant ranks and a moving rank-three fourth missing part of its invariant core remain separate.

## Replay

The direct pins are the exact unanchored prefix theorem (including its rational polynomial identities), the quadratic-to-cubic numerical obstruction, and the common high forward theorem. The new result is the complete early numerical-origin placement proof and its grade-faithful original-tableau consequence. No whole-tableau Lean certificate or unrestricted stage bound is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
