# A signed literal-clock receiver excludes every nonbinary ninth earlier failure

**Result.** In the original real strict width-nineteen ordinary ERK12
protected escaping nonneutral \((r,q)=(4,3)\)
[first-six setting](../erk12-nineteen-nonneutral-four-three-first-six/README.md),
suppose the later \(a\)-fibre is nonbinary and \(c_4=c_5=a\).
Then the earlier fixed failure \(e\) is at physical stage at least 10.
This does not assume its physical \(F_6\)-read is zero, nor assume
the two earlier unrepeated clocks are distinct.

## 1. Same-clock receiver lemma

Restrict a pure space \(F_j\) to an actual prefix of one numerical
clock \(x=z\). If its image does not contain the constant column,
then in that same prefix there is a row \(r\) with
\[
                            rF_j=0,\qquad r\mathbf 1=1.            \tag{1}
\]
This is the finite-dimensional separation of a vector from a linear
subspace. If it is the first such failure, every row as in (1) must
have nonzero read at the last, first-failing physical coordinate:
otherwise it would contradict the previously available constant
on that earlier local prefix. If a separate dirty indicator is
in \(F_j\) and there is no mixing between the dirty and nondirty
parts of the pure restriction, the receiver can be supported only
on the nondirty peers. Indeed, the dirty indicator already realizes
the constant over the dirty peers, so the missing constant is
exactly on the nondirty image.

For any genuine numerical column \(v\) of grade at most \(j\) with
scalar model \(P_v(X)\), (1) gives
\[
                               rv=P_v(z).
\]
Indeed the difference from \(P_v(x)\) lies in \(F_j\), and the
actual support is at a single numerical clock. In particular for
a genuine input of grade at most \(j-k\) this applies to its actual
\(k\)-fold advance \(A_0^kv\), where \(A_0=A/t,\ x=c/t\), with
\[
                         rA_0^kv=(I^kP_v)(z).
\]
These are individual original RK readings, not the assertion that
\(rA_0\) is a row in any modified tableau. If \(r\) is supported
through physical \(m\), strict causality makes \(rA_0^k\)
supported through \(m-k\).

## 2. Ninth failure in the original tableau

The [same-clock timing](../erk12-nineteen-nonneutral-four-three-same-clock-affine-early-e/README.md)
already gives \(i_e\ge9\), and \(i_e\ge10\) for \(c_6\ne c_7\).
Suppose \(i_e=9\), with \(S=x_6=x_7\) and \(E=e/t\), \(t=a/2>0\).
If \(S\ne E\), at most one earlier nondirty stage is at \(e\),
namely possible old 8. It would have a nonzero \(w\)-read, since
there is no nondirty accessory at \(e\): the independent spare
is already needed at the repeated 6/7 clock, as in §1 of the
[repeat reduction](../erk12-nineteen-nonneutral-four-three-nonbinary-pa-repeat-pure-e9/README.md).
A first (or second after a nonzero first) nondirty failure is
pure-six zero by the
[nonbinary timing proof](../erk12-nineteen-nonneutral-four-three-nonbinary-first-five-a-timing/README.md).
The actual [eighth primitive gate](../erk12-nineteen-nonneutral-four-three-nonbinary-pa-repeat-eighth-gate/README.md)
excludes that pure ninth.

It remains \(S=E\). There is a nondirty accessory at \(e\)
(as in the repeat reduction); with the nondirty \(a\)-line and
the separate \(d\)-line this exhausts \(U\). Thus the dirty
indicator splits off and all physical \(F_6\)-restrictions for
the \(e\)-prefix satisfy the premise of (1), by the definition of
the first fixed failure in the
[fixed-cubic firstness theorem](../erk12-nineteen-nonneutral-four-three-fixed-cubic-firstness/README.md).
Normalize \(r\) there, supported on the nondirty \(e\)-cohort
through 9. This also accounts for a numerically \(e\)-valued
literal raw 2, which is dirty and need not enter \(r\).
No assumption on the ninth amplitude is introduced.

Use \(g\) and \(\mathfrak D=(5/4)A_0g\) from the genuine
[pure-six path](../erk12-nineteen-nonneutral-four-three-pure-six-zero-path/README.md).
Their respective grades are 4 and 5. By the grade-six \(A_0^2g\)
read of (1),
\[
 rA_0\mathfrak D=(5/4)\int_0^E(E-X)X^2(X-2)^2\,dX\ne0.
\]
The positivity is literal, equivalently the integral is
\(E^4((E-3)^2+1)/30\). As \(\mathfrak D=0\) through 7 and
\(\lambda=rA_0\) is supported through 8, this gives
\(\lambda_8\mathfrak D_8\ne0\). Now the actual stage-8
census in §1 of the repeat reduction applies: its proofs of
nondirtiness and of \(Z=x_8\notin\{1,2,S\}\) use only this
nonzero corrected read, not purity of ninth. In particular old 8
cannot join the \(e\)-cohort; if it did, the true same-clock affine
test through 8 gives exactly the two old 6/7 amplitudes and their
unchanged \(W\)-reads. Away from those three exceptional clocks,
it has the actual model value \(P_n(Z)\), with the same check
at numerical zero as in that proof.

The only dirty donor through 8 is then literal 2; this means
\(\lambda_2=0\) since \(r A_0 d=0\) from the actual \(F_3\)
condition and \(d_2\ne0\). This last claim concerns the signed
row \(\lambda\), not the original \((A_0)_{92}\).
The two compensated grade-four/five inputs \(g_4,xg_4\)
of §2 in the repeat reduction therefore have exactly the
same donor supports, with unchanged literal origin and pooled
\(S\)-taps. Their scalar primitives, and those of the degree-four
and degree-five donor polynomials in that section, apply to
\(\lambda\) by (1). This yields the same necessary scalar equation
\((D^2-NR)(S)=0\). Here \(S=E\), which the exact replay in the
repeat reduction excludes for every fixed orientation. Thus the
ninth earlier failure is impossible.

This proves the chronology \(i_e\ge10\) in this guarded nonbinary
\(p=a\) chart only. The new receiver lemma is ordinary linear
algebra with true grade hypotheses, no row surgery and no sign of
any original output weight. No compiler or new arithmetic replay is
needed; the linked two-prime gate is reused at precisely \(S=E\).
