# The missing late head has an inert pure column on the two redundant clocks

**Result.** Consider a real strict width-nineteen ordinary rooted
ERK12 tableau in the protected full-spread solitary chart
\[
 bA=bY,\quad (bA)_{18}\ne0,\quad (f_5,f_6)=(5,7),\quad
 F_6=F_5+CF_5,\quad (\dim L_4,\dim L_5;r,q)=(4,5;5,3),\qquad d\in U .
\]
Assume actual invariant eighth rank, \(E_8=\mathcal H=K^\perp\),
and that exactly seven of the eight genuine head features are
visible strictly before the fourth positive fixed failure.
Let \(t\) be the original first reveal of the eighth head at
clock \(\xi\). Let \(j<18\) and 18 be the two physical local
redundancies, and \(m\) the fifth fixed failure, of clock \(a\).
Then \(\xi\ne a,p\) and the actual localized head column
\(x=w^\xi\) starts at \(t\), has \(s x\ne0\), and satisfies
\[
                  A x=0,\qquad Bx\in K,\qquad
                  \operatorname{supp}(x)\subseteq\{t,j,18\} .
\]
Here \(B=\operatorname{diag}(b)\), and \(p=c_4=c_5\) is the
compulsory early clock. In particular
\(\xi\in\{c_j,c_{18}\}\). If exactly one of these two coordinates
\(i\in\{j,18\}\) is at \(\xi\), then \(t<i\), both \(x_t,x_i\)
are nonzero, and exactly one of the following holds:

* both original scores \(b_t,b_i\) are zero;
* \(x\) is a nonzero multiple of \(e_t+e_i\),
  \(b_t=-b_i\ne0\), and the two original stages agree on the
  entire actual \(E_8\). Their full outgoing columns are opposite.

In particular if \(i=18\), this is the second alternative and
the only outgoing taps from either peer are into the terminal.
This necessary geometry is not a claim that equal comparisons
through grade eight are full order-preserving duplicates.
Cases with both redundant clocks equal to \(\xi\) are retained.
No numerical ordering of the clocks or individual weight signs
is assumed.

Use true rooted grade equal to size minus one, \(C=\operatorname{diag}(c)\),
\(Y=I-C\), and use the actual forward and backward spaces of the
[neutral head census](../erk12-nineteen-full-spread-neutral-head-census/README.md).
In particular the invariant local pure carrier \(\mathcal G\) is
spanned by the localized \(U,w\) features, \(B\mathcal G\subset K\),
and the full \(\mathcal H\) adds the genuine fixed scalar pools.
Throughout this proof \(A\) and \(b\) stay original.

## 1. A genuine fixed-score primitive removes the only possible intervening tap

By the [invariant timing](../erk12-nineteen-five-head-three-adjoint-invariant-eighth-timing/README.md)
and [two-score relay](../erk12-nineteen-five-head-three-adjoint-invariant-eighth-relay/README.md),
actual \(E_9\) has rank eighteen, the fourth failure is at 14,
and \(t,m,j\) occupy physical 15,16,17 with \(m<j\).
The unit is literal 19, \(b_{19}=1/42\), and
\(\eta=1-c_{18}\ne0\), \(h_{18}=-b_{18}\eta^2\ne0\).
Write \(\chi=1-a\), \(\rho=2\chi/3\), \(z=1-c_j\), and
\(h=2bYA-bY^2\). Choose the actual normalized redundancy rows
\(r_j,r_{18}\in K\) of that same relay proof. Each is a local
same-clock comparison using only its own physical coordinate
and strictly earlier retained proxies. Their read matrix on
\(j,18\) is the identity. Set \(\ell=r_jA\).

Because \(hA\) kills \(E_8=\mathcal H\) and
\(h=h_jr_j+h_{18}r_{18}\), on the **whole** \(\mathcal H\) we have
\[
    r_{18}A=\delta\,\ell,\qquad
    \delta=\frac{h_j}{b_{18}\eta^2} .                           \tag{1}
\]
Take the auxiliary \(\bar b\) of the relay proof,
so \(b-\bar b=b_jr_j+b_{18}r_{18}\). Its only support after
\(m\) is the literal unit, and its coefficient at \(m\) is
nonzero. Indeed the original fixed-failure detector on that
clock has a nonzero latest coefficient and nonzero pool. Now
\(j>m\), so the auxiliary score has zero \(j\)-read already
and no further subtraction changes that latest coefficient.
Unit is killed by every positive \(Y\)-mark.

On \(\mathcal H\), use the genuine \(h/2\) and
\(bY^2A-bY^3/3\) and then (1):
\[
 \begin{aligned}
 \bar bY A &= bY^2/2-D_1\ell,\\
 \bar bY^2A&= bY^3/3-D_2\ell,\\
 D_1&=b_j z+b_{18}\eta\delta\ne0,\qquad
 D_2=b_j z^2+b_{18}\eta^2\delta=\rho D_1 .
 \end{aligned}                                                  \tag{2}
\]
The last two facts are precisely the original fifth-failure
pairings of the relay proof, not fitted conditions on the
auxiliary row. Subtracting the two rows of (2) gives the exact
identity on the original \(\mathcal H\)
\[
       \bar bY(Y-\rho I)A=b\bigl(Y^3/3-\rho Y^2/2\bigr).        \tag{3}
\]

The [first-five inlet](../erk12-nineteen-aligned-five-seven-five-head-solitary-repeat/README.md#2-the-original-first-five-debit-and-the-required-extra-pole)
proves that the actual \((u,w)\) reads are independent at the
original pair 4,5 at \(p\). Thus the missing feature cannot be
at \(p\). Off \(p\) the only possible local invariant core is
\(\mathbb R d\) at \(c_2\); it is visible by physical 2 and its
support is disjoint from \(w\) by the
[actual grade-seven read](../erk12-nineteen-aligned-five-seven-five-head-solitary-repeat/README.md#3-genuine-grade-seven-multiplication-clears-the-old-quadratic-support).
Consequently invisible \(w^\xi\) on the strict prefix of \(t\)
means it is zero on that prefix (a correction by \(d\) would be
forced zero at physical 2). Indeed \(x=w^\xi\in\mathcal G\)
has \(x_t\ne0\) and is supported at that one clock from \(t\)
onward; the actual neutral head coefficient \(s x\) is nonzero.

For any polynomial mark \(Q\), \(bQ(Y)x=0\): the marked
column is a scalar multiple of \(x\), and
\(b x=(Bx)\mathbf 1=0\) since \(Bx\in K\).
Thus (3) has zero right side on \(x\). If \(t>m\) then all
nonunit auxiliary advances on \(x\) are already zero by
strictness. If \(t<m\), the only permitted event order is
\(t=15,m=16,j=17\); there is no intermediate stage. The only
auxiliary marked coefficient at a recipient after \(t\) is at
\(m\), and its factor \(\chi(\chi-\rho)=\chi^2/3\) is nonzero
because \(a\) is an interior fixed clock. Equation (3) gives
\[
                       A_{m,t}x_t=0 .                          \tag{4}
\]
In either order \(\bar bY A x=0\), so the first identity of
(2) with \(D_1\ne0\) gives \(\ell x=0\), and (1) gives
\(r_{18}A x=0\). The genuine row \(\ell\) belongs to
\(\operatorname{Ann}(E_7)=L_4=K+sP_1(C)\). Its affine class
is nonzero at the last fixed clock \(a\), since the relayed
original read \(\ell z_5\ne0\) and \(z_5\) is localized there.
As \(\ell x=0\) but \(s x\ne0\), its class vanishes at
\(\xi\). In particular \(\xi\ne a\).

## 2. Exact original vanishing and the two-coordinate alternatives

The advancing vector \(Ax\) is zero at every original
physical coordinate through 14 and at \(t\) by strictness.
It is zero at \(m\) by (4) when \(t<m\), and by strictness
otherwise. At the remaining coordinates \(j,18\), its local
comparisons \(r_j Ax=r_{18}Ax=0\) express the read as a
linear combination of strictly earlier reads; applying them
in ascending order proves that both actual reads are zero.
Thus \(Ax\) is supported at most at physical19. Actual
alignment gives \(bAx=bYx=0\), so \(b_{19}\ne0\) kills the
last read as well. This proves the full identity \(Ax=0\),
not merely zero projected or localized advances.

Since \(x\) is at one clock, \(x_m=0\) by \(\xi\ne a\).
Also all genuinely pure localized features \(\mathcal G\)
have zero terminal read. Thus \(x\) is supported within
\(\{t,j,18\}\). If it were supported at \(t\) alone then
\(Ax=0\) would give a literal zero matrix column \(A e_t\)
and \(b x=0\) would give \(b_t=0\). Such an actual inert raw
stage can be deleted, preserving the actual constant, strictness,
and every elementary weight: no other stage reads it and its
own score is zero. This contradicts the
[real order-twelve width-eighteen floor](../erk12-eighteen-real-coverage-join/PROOF.md).
This is the only use of the floor in this proof beyond the
cited standing rank/terminal facts. Therefore at least one
redundant coordinate lies at \(\xi\) with nonzero \(x\)-read.

If only one redundant coordinate \(i\) shares the head clock,
then both \(x_t,x_i\) are nonzero and \(t<i\). The two exact
zero reads \(b x=0\) and \((Bx)x=0\) (the latter from
\(Bx\in K\) and \(x\in\mathcal H\)) imply
\[
 b_t x_t+b_i x_i=0,\qquad b_t x_t^2+b_i x_i^2=0 .
\]
Either both scores vanish, or both are nonzero and these two
identities force \(x_i=x_t\) and \(b_i=-b_t\).
In the latter case, for every actual \(y\in\mathcal H\),
\((Bx)y=0\) gives \(y_i=y_t\). The conclusion is literal
through true grade eight because \(E_8=\mathcal H\).
The full opposite columns follow from \(Ax=0\).
When \(i=18\) the protected score there is nonzero and its
only possible strict outgoing tap is into the terminal, so
the same is true of the other actual peer.

All new steps are written exact row and chronology algebra.
The only prior scalar arithmetic is that of the reusable relay
and its fixed-failure detector. Neither this result nor the
through-eight equality asserts a full reuse of those stages.
The unrestricted real interval remains **19–21**.
