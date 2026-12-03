# Actual later return quartic tests for a single live repeated printed share

Keep the real fixed-first-nine two-print 12+8 fold with
sole first reverse origin, two proper off singletons, one
repeated proper printed shared label and three other
proper shared singletons. Only one of the three appended
old printed labels is old-only; its actual printed value
is nonzero. All individual new weights are live.
Use the actual grouped rank flag: the proper \(D_0,D_1\)
vanish, \(H=D_2\) is supported on the physical pair with
zero weighted residual pairing, all singleton residuals are
live, and the grouped \(G=MH\) tests give the nonzero shared
cofactor. The true \(W_{10}^0,W_9^0\) are \(\langle H,G\rangle\)
and \(\langle H,G,XG\rangle\), respectively. These are the
pre-chronology conclusions of the [actual shared rank argument](../dirk14-degree-seven-two-off-repeated-printed-return-after-one-cap/README.md). This arithmetic leaf tests
the two later positions of the second physical repeated
copy (after two or after three shared singletons).
It does not assume any identified or averaged physical
stage profile. No ordinary order-14 completion exists
in these two timings.

## The true third singleton and the fourth scalar condition

Normalize the first proper clock \(p\) to \(1\),
and let \(r,t\) denote the normalized first two
distinct singleton clocks before the return.
Here \(H\) is zero at each singleton. The true
\(D_3/w=\beta h+\delta g\) and
\(D_4/w=\alpha h+b_4(X)g\), with \(b_4\) affine.
The literal second \(P_2\) row, and the third
\(P_3\) read using \(X(X-r)(X-t)\) away from the
sole donor \(p_1\), give
\[
 g_r=\frac{r^3}{36(r-1)},\qquad
 \delta=3(1-r)(2-r),\qquad
 g_t=\frac{t^3(2r-t)}{36(1-r)(r-2t)}.
\]
These are actual original marked actions.
The polar \(r=2t\) fails in its undivided
comparison; \(2r=t\) would give a forbidden
zero singleton \(g_t\). The replay also
checks both factors at every complete split
assignment.

In either chronology, write \(L_x=W_xQ_8'(x)F_x\)
at the original numerical sites, with \(b=L_q\)
in unscaled old printed units. Put
\[
 S_x=\frac{b-L_x}{(x-q)K(x)},\qquad
          K(x)=xQ_{\rm off}(x),
\]
where the arguments here are **physical unscaled**
clocks. These are the true weighted \(\Gamma\) pools
times their shared cardinal derivatives, up to the
nonzero common old scale power, by the exact
seven/eight-label identity in the earlier return proof.
At both singleton reads the actual grouped cofactor
therefore gives the first affine equation
\(S_r g_r-S_t g_t=0\).

If the return is after two, use the literal quartic
polynomial \(P=X(X-1)(X-r)(X-t)\). It vanishes on all
scalar donors at \(r,t\) and at **both** \(p\) copies.
Let \(J_P(x)=\int_0^x P\) and \(B(x)=b_4(x)-(1+r+t)\delta\).
The two actual singleton scalar equations give the
affine interpolation \(B(r)=-J_P(r)/g_r\),
\(B(t)=-J_P(t)/g_t\). At the repeat sum the two
literal \(P\) reads with their own weights
\(w_i\Gamma_i\). The \(H\) terms cancel, giving the
actual condition
\[
                 S_p J_P(1)+(S_rg_r)B(1)=0 .
\]
In particular this does **not** divide by the repeat
pool or by a difference of repeated heights.

If the return is after three, the fourth singleton \(v\)
still sees only \(p_1\), not its later copy. The true
degree-four ratios at \(r,t\) are obtained from the
same vanishing scalar polynomials, fixing \(b_4(v)\).
Use instead \(P_v=X(X-r)(X-t)(X-v)\), zero at all
its literal earlier donors and itself except \(p_1\).
Its original \(p_1\)-tap is \(6g_v\). The true
condition is therefore
\[
 S_v\!\int_0^v P_v+
   (S_rg_r)\,[\,b_4(v)-(r+t+v)\delta-6P_v(1)\,]=0 .
\]
This tests the original pre-return singleton and
does not fit the subsequent repeated row.

## Exact affine exhaustion

The first two original old printed \(L\)'s are
known, live and distinct. Only the last appended
old \(L_f\) is free. If \(q=f\), the one affine
control is \(b\); otherwise \(b\) is known and the
one affine control is \(L_f\) at its shared site.
Both equations in either case above are affine
in that same control. If neither uses it
(which is known from the literal labels), test
the original constants. Otherwise use the
undivided two-by-two affine determinant. The
test never divides by an unguarded old control
coefficient.

At the completely split prime 4253, all 12960
heads (off pair, inherited label, actual old
append order, old-only appended choice, repeated
printed choice, and singleton chronology) are
included. For return-after-two, 11520 determinants
and 1440 constant cases fail. For return-after-three,
8640 determinants and 4320 exact constant cases
fail. There is no missing polar at the true
third singleton. The earlier finite free
ordered-root unit argument applies to the whole
set, so these are characteristic-zero real
obstructions, not a finite-field search claim.

## Exact replay

The executable pins the actual old clean solve,
checks the two original low scalar formulas,
and enumerates both later-return orientations
with their complete constant/control cases.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
