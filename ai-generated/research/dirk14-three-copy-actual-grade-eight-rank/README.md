# The actual grade-eight rank of a restored three-copy fold

In the real three-copy degree-five decoder fold described
below, ordinary order fourteen forces the actual cumulative
size-eight residual span to have **dimension eight**. The
restored \(\sigma\) is the only input in the size-seven
residual space whose primitive lands back in the degree-seven
polynomial band. In particular the literal new block
cannot commute with clock multiplication. No particular
signed \(G,H\) flags, weight liveness, or origin weight
are assumed.

## Actual residuals and the original order tests

Use \(X=1-c\), and let \(1,a,b\) be the three distinct
reflected old copy clocks, with all other old output
weights zero. Put \(B=(X-1)(X-a)(X-b)\),
\(F=B^2\), and \(\sigma=-2BB'\), where the minus sign
is the derivative in the forward clock. Require a literal
degree-five old decoder \(D\) with the old copy evaluation
and primitive identities. Use the actual fold
\[
 (Av)_{\rm new}=EJ_cD(v_{\rm old})+NZ(v),\qquad
 Z(v)=v_{\rm new}-ED(v_{\rm old}) .
\]
The old decoder is pure through size five, has only
the \(\sigma\) discrepancy line at size six, and its
size-seven discrepancies span \(BP_3\). The actual
lower triangular new block restores \(N\sigma=F\)
on the new stages. These hypotheses in particular
apply to the
[original three-copy old bank](../dirk13-two-free-copy-eight-bank/README.md)
on its stated literal non-polar domain. The last reverse
new clock \(z\) is disjoint from the three old copies.
The new clocks need not otherwise be distinct.

Let \(Z_{\le8}\) be the linear span of the actual
residuals of all trees through size eight, and let
\(U=BP_3\) on the new coordinates. The restore gives
pure new elementary profiles through size seven:
children through size five are decoded exactly, and
the sole size-six discrepancy has its true primitive
restored. Thus the size-seven residual span is exactly
the evaluations \(U\). At size eight a root can either
have only children of size at most six, or have
one size-seven child with no siblings. The literal
fold shows that its residual is in \(BP_4+NU\).
For the polynomial part the degree is at most seven
and the true old copy evaluations force the factor
\(B\). Conversely the actual size-eight bush gives its
degree-seven residual with nonzero leading coefficient.
Together with \(U\), it spans all evaluations of
\(BP_4\). Each extension of a size-seven tree gives its
\(NZ\) term modulo that polynomial band. Hence this
is an equality of actual spaces:
\[
                            Z_{\le8}=BP_4+NU.              \tag{1}
\]

With \(w\) the new physical weights and \(M=N^T\)
in reverse chronology, let
\(D_j=M(wX^j)-wJX^j\), where \(J\) integrates from
zero. Ordinary order \(p\) implies scalar degree
\(p-1\) and \(D_j\perp U\) for \(0\le j\le p-8\).
Indeed the literal fold and exact old copy primitives
give
\[
 L_j(Av)-L_{j+1}(v)/(j+1)=D_j\cdot Z(v)
\]
for the full scalar evaluation \(L_j\) using
\(bX^j\). The two pure decoder parts cancel by
integration by parts, through degree \(j+6\).
For a size-seven tree, both reads on the left
are linear combinations of actual trees of size at
most \(7+j+1\) by expanding \(X=1-c\) and padding a
root with the required leaves. The pure targets
agree under the same integration by parts.
Thus these are original-order consequences.

## The positive-integral dimension test uses no origin guard

For \(11\le p\le14\), put \(W=(Z_{\le8})^\perp\) on
the physical new coordinates and \(C=B(X)(X-z)\).
Then \(W\) annihilates \(CP_3\subset BP_4\), and
\(M W\) annihilates \(U\) by (1). Restrict \(W\)
to the first \(n-1\) physical reverse rows, where
\(n\) is the number of new physical rows. That
restriction is injective: a vector supported at the
last row cannot kill \(B\) unless it is zero, since
\(B(z)\ne0\).

If \(\dim W>n-(p-6)\), then the \(p-7\) scalar
input parameters in \(wP_{p-8}\) and the \(\dim W\)
parameters in \(W\) exceed \(n-1\). Therefore there
are \(q\in P_{p-8}\) and \(f\in W\), not both
zero, with \(wq=f\) before the final reverse row.
Injectivity gives \(q\ne0\). The comparison need
not force \(q(0)=0\); none is needed.

Exactly as in the
[pre-anchor rank proof](../dirk14-three-copy-localized-pair-pre-anchor-cap/README.md),
test first on \(CP_3\), which drops the final and
all old weighted rows. Then send \(wq-f\) through
the original reverse lower triangular \(M\);
its support stays on the final row. Test this
new vector on \(CP_2\subset U\). The exact scalar
and high tests now give
\[
         \int_0^1 q C P_3=0,\qquad
         \int_0^1 (Jq) C P_2=0 ,
\]
both through degree \(p-1\). For a test \(s\in P_2\)
in the second integral, integrate by parts using
\(\Psi_s(X)=\int_1^X C(t)s(t)\,dt\); the boundary
terms vanish at \(0\) and \(1\). Divide the primitive
by \(C\), with quotient of degree at most three.
Its remainders fill \((X-1)P_2\). Indeed a zero
remainder would give four distinct real zeros of
\(\Psi_s\); Rolle across each successive root pair
would force three distinct zeros of \(s\), since
\(C\) has no intervening root. This argument has
no interior-site hypothesis. Subtract the quotient
part using the first integral. We have
\(\int q (X-1)P_2=0\), and together the tests give
\[
 \int_0^1 q(X)(1-X)P_6(X)=0,\qquad
 P_6=P_2+(X-a)(X-b)(X-z)P_3 .
\]
The last equality is simple monic division. Testing
with \(q\) itself yields \(\int_0^1(1-X)q^2>0\),
a contradiction. This proves
\(\operatorname{rank} Z_{\le8}\ge p-6\) without a
weight condition at zero or elsewhere.

At order fourteen the rank is at least eight.
On the other hand \(BP_4\) has dimension at most five,
and \(U\) dimension at most four. The nonzero
\(\sigma\in U\) maps into \(F\in BP_4\), hence
\(NU\) adds at most three dimensions. Nonzeroness
of \(\sigma\) as an evaluation follows from its
restore since \(F(z)\ne0\). Thus rank is exactly
eight, \(U\) has full dimension four, and the
kernel of \(u\mapsto Nu\bmod BP_4\) is exactly the
restored line.

In particular \(X\sigma\in U\) is independent of
\(\sigma\) because \(U\) has full evaluation rank.
Its image \(N(X\sigma)\) is not in \(BP_4\), while
\(XN\sigma=XF\) is in \(BP_4\). Therefore
\[
                       [N,X]\sigma\notin BP_4 .
\]
A diagonal block, or any block with taps only within
equal-clock classes, is excluded in this restored
three-copy architecture. This is not an unrestricted
stage bound.

## Exact rank illustration

The replay illustrates the difference between restoration
and the true rank requirement. Use reflected old copies
\(1,2/3,1/3\), where the actual old bank has non-polar
forward ratio \(2\), and new reflected labels \(i/17\),
\(0\le i<12\). The diagonal block
\(N_0=\operatorname{diag}(F/\sigma)\) is literal and
restores \(\sigma\) but has rank-seven \(BP_4+N_0U\).
In reverse ordering add the two causal taps in row \(0\)
at columns \(1,2\), with entries \(\sigma_2,-\sigma_1\).
They preserve the restore and make \(BP_4+NU\) have
rank eight. The commutator now lies outside \(BP_4\).
This is an exact restored fold rank check, **not** an
order-fourteen method: even after exact degree-fourteen
scalar weights are assigned, the true \(D_0\) test on
\(B\in U\) is strictly nonzero.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
