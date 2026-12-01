# The numerical midpoint annihilator cannot saturate after one clock mark at a small pure gain

**Reusable result.** Let a strict real ERK tableau have
ordinary rooted order at least \(2n\), \(n\ge2\), using grade
equal to rooted size minus one. Write \(W=\operatorname{Ann}(E_n)\)
for the full actual numerical annihilator and \(Y=I-C\)
for the reflected diagonal clock. If \(W+WY\) is
clock-invariant, then
\[
                           f_n-f_{n-1}\ \ge\ \lfloor n/2\rfloor .
\]
In particular for order twelve and gain \(f_6-f_5<3\),
even the first clock spread \(W+WY\) cannot be invariant.
Invariance of \(W\) alone is its special case. This is
independent of the width, signs, zero-weight count and
repeated physical abscissae. It uses the full annihilator,
not just a potentially smaller genuine backward room.

**Scoped application.** At aligned real width nineteen,
\(f_5=5,\ f_6=7,\ \dim L_5=5,\ \dim L_4=4\),
the actual dual rooms are one-escape:
\[
            W=K+sP_{q-1}(Y),\qquad W+WY=K+sP_q(Y),\qquad
            L_4=K+sP_{q-2}(Y).
\]
Here \(K\) is the maximal invariant subspace of \(W\),
\(\dim K=5-q\), \(2\le q\le5\). If \(\dim L_3=3\)
then \(q\ge3\) and \(L_3=K+sP_{q-3}\). These are actual
grade and clock-spread conclusions, not an exclusion
of the protected aligned chart or a change to **19–21**.

## 1. Spectral localization is paid on the original pure flag

Let \(B=\operatorname{diag}(b)\). For any genuine
\(u\in F_{n-1}\) the ordinary product pairing with any
\(v\in E_n\) is zero: the first model is pure and the
genuine product cap is \((n-1)+n=2n-1\), within order
\(2n\). Thus the row \(u^{\mathsf T}B\in W\).
Also \(F_{n-1}\subset\operatorname{Ann}(W+WY)\):
it lies in \(E_n\), as does \(YF_{n-1}\subset F_n\),
both at their actual grades. The row room \(W+WY\)
kills the constant, since both \(\mathbf1,Y\mathbf1\)
are true members of \(E_n\).

Suppose \(W+WY\) is invariant. For any original
numerical clock \(x\), let \(\Pi_x\) be the diagonal
projector retaining all its physical rows. It is a
polynomial in \(Y\) by finite interpolation on the
distinct **numerical** values, without dividing by any
weight. Then \(u_x=\Pi_x u\) annihilates \(W+WY\):
for any \(r\) therein, \(r\Pi_x\) also lies there.
In particular \(u_x\in W^\perp=E_n\) as an actual
numerical vector. Its original origin read is zero
since \(u\) was pure and the projector is diagonal.

Moreover \(u_x^{\mathsf T}B=(u^{\mathsf T}B)\Pi_x\)
because the two diagonal maps commute. This row lies
in \(W+WY\) (not necessarily in the smaller \(W\)).
It therefore has constant read zero, which is exactly
the **individual clock pool** \(bu_x=0\), including
any signed peers and any zero ordinary coefficients.
Thus its actual moments \(b C^j u_x=x^j bu_x=0\)
for \(0\le j\le n-1\) all vanish.

Choose a genuine grade-\(n\) model \(P\) for \(u_x\).
Its zero read at the literal origin makes \(P=XP_0\)
with \(\deg P_0\le n-1\). The stated moment tests cost
at most \(n+(n-1)=2n-1\), so they give
\(\int_0^1 X P_0(X)^2\,dX=0\), and \(P_0=0\).
Hence \(u_x\) is an **actual** member of \(F_n\),
not just a graph projection or a silent marked column.
The span \(U\) of these pieces, for every \(u\in F_{n-1}\)
and every numerical clock, is clock-invariant and
satisfies
\[
                              F_{n-1}\subset U\subset F_n .
\]

## 2. The resulting invariant intermediate pays the outgoing gain

Apply the
[actual invariant-intermediate Hermite lemma](../erk12-eighteen-two-ghost-f6seven-k2-complete/README.md#1-the-small-clock-spread-would-contain-an-invariant-forward-intermediate)
with genuine \(U\) and target \(Z=F_n+AU\).
For completeness, the relevant accounting is as follows.
The map \(u\mapsto Au+F_n\) kills \(F_{n-1}\) by the
true pure advance, so
\(\dim(Z/U)\le f_n-f_{n-1}\).
At least \(k=\lfloor n/2\rfloor\) distinct nonzero
ordinary scored numerical labels exist: otherwise \(X\)
times their squared hull has degree at most \(2k-1\),
positive integral, and zero original quadrature.
The localized pure room \(U_x\) cannot match the
constant on any such full fibre, since its individual
\(b\)-pool is zero. In the actual physical chronology
take the first \(k\) distinct nonzero failures of the
constant to match \(U\); repeated peers and failed
zero-pooled labels are allowed.

For the first \(k-1\) labels \(a_i\) use
\(H(X)=X\prod_{i<k}(X-a_i)\). A single actual invariant
core vector clears \(H(c)\) on all strict predecessors
of the \(k\)-th failure: earlier failed fibres and
zero have zero scalar target, and all other fibres
are matchable. Mark that same core vector by
\(q(C)\), \(q\in P_{k-1}\). It stays in \(U\), and the
advanced scalar input has degree at most \(2k\le n\).
The advance minus its true scalar primitive model
lies in \(Z\), using the genuine pure primitive errors
in \(F_n\) and the core advance \(AU\).
If this difference belongs back in \(U\), strictness
at all \(k\) failures forces the primitive \(J(Hq)\)
to vanish at their labels. It vanishes at zero, and
its derivative vanishes at zero and the first \(k-1\)
failure labels. Thus it has at least \(2k+1\) zeros
with multiplicity in degree at most \(2k\), so \(q=0\).
This gives \(\dim(Z/U)\ge k\) and proves the claim.
No rooted properties of a shortened tableau have
been used.

For example if \(W=K_0+\mathbb R\sigma\) with invariant
\(K_0\) and \(\sigma\) representable modulo \(K_0\) on
at most two numerical clock fibres, \(W+WY\) is already
invariant by interpolation on those two fibres. Thus
this chart too cannot occur at a midpoint gain below
\(k\), even if \(W\) itself was noninvariant. The
application concerns a true numerical row representative,
not merely two visible weights.

## 3. Exact original fourth-grade head, only at its stated rank

At the stated width-nineteen ranks, \(W=L_5\) by the
true grade cap and \(\dim E_6=14\). True \(L_4Y\subset W\)
and its rank four give \(\dim(W+WY)\le6\).
Sections 1–2 forbid invariance of either \(W\) or its
first spread, so its dimension is exactly six.
Here is the needed one-escape decomposition, written
for rows. Let \(W_i=\{v\in W:vY^j\in W,\ 0\le j\le i\}\).
Then \(W_0/W_1\) has rank one and multiplication by
\(Y\) induces an injection
\(W_i/W_{i+1}\to W_{i-1}/W_i\) at \(i\ge1\).
These ranks stay one until stabilization at the true
maximal invariant \(K\). If \(q=\dim(W/K)\) and
\(s\in W_{q-1}\setminus K\), its powers through \(q-1\)
have successive nonzero filtration reads and span
\(W/K\); \(sY^q\notin W\) adds exactly the one extra
row. This yields the asserted forms of \(W,W+WY\).
The quotient clock is split diagonalizable, and has at
least \(q+2\) effective \(s\)-labels: with at most
\(q+1\), \(sP_q\) would be invariant in the quotient
by interpolation, and the full spread would be
invariant. This counts actual effective numerical
labels modulo \(K\), not ordinary or Beta scores.

The true \(L_4\subset W_1\) has the same rank four,
hence equals \(K+sP_{q-2}\) with \(P_{-1}=0\).
If \(q=1\), this \(L_4=K\) is invariant.
The
[two-detector outgoing backward proof](../erk12-nineteen-aligned-minimum-small-labels/README.md#1-two-labels-three-labels-and-the-intervening-invariance-obstructions)
forces a gain at least two into actual \(L_5\),
contrary to the gain one. Thus \(q\ge2\).
If \(\dim L_3=3\), the genuine \(L_3Y\subset L_4\)
gives \(L_3=W_2\). At \(q=2\) this makes \(L_3=K\)
invariant with outgoing gain one, equally forbidden;
otherwise it gives the stated head formula at
true grade three.

Finally \(h=2bYA-bY^2\in L_2\) and its first two
clock marks lie in \(L_4\); since \(L_4=W_1\), this
puts \(h\) in \(W_3\). In particular \(q\le3\)
forces \(h\in K\), active on at most \(5-q\) distinct
numerical labels, irrespective of weight signs.
For \(q=4\) its possible head is constant modulo
\(K\), while for \(q=5\) the actual head is affine.
This last classification does not assign lower actual
grades to a generic \(s\)-multiple.

[MidpointClockSpreadCosts.lean](MidpointClockSpreadCosts.lean)
checks the even-order grade caps and rank arithmetic in
stock Lean. The spectral localization and real tableau
proof are written.
