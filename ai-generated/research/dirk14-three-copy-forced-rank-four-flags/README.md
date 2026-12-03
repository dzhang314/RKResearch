# Forced real rank-four flags in the restored three-copy fold

Use the
[actual grade-eight rank theorem](../dirk14-three-copy-actual-grade-eight-rank/README.md)
for a restored real three-copy decoder with
\(U=BP_3\), \(B=(X-1)(X-a)(X-b)\).
Assume the physical new clocks are disjoint from all
three old copies and have at most one repeated pair.
These conditions hold on the respective local
eight-old fold charts but are not universal DIRK
conditions. The new block is the actual lower
triangular \(N\); all old-copy profile and
restoration assumptions of that theorem remain.

At ordinary order fourteen there must be at least
**twelve physical new rows**. With twelve, the actual
ranks through grades 8 to 12 are exactly
\(8,9,10,11,12\) and \(D_0=D_1=0,\ D_2\ne0\).
For eight old rows this is an architecture-specific
twenty-stage floor, **not** an unrestricted real
DIRK14 lower bound. It also recovers the true
rank-four diffuse flags below without assuming a
particular scalar numerator construction.

## Genuine padding and the stalled clock space

Let \(Z_m\) denote the cumulative span of the actual
residuals of rooted vectors through size \(m\).
For \(m\ge7\), \(U\subset Z_m\) and
\[
             X Z_m\subset Z_{m+1},\qquad N Z_m\subset Z_{m+1}.
                                                               \tag{1}
\]
For clock marking, the actual difference between
\(Z(cv)\) and \(c Z(v)\) is the decoded polynomial
\(c D(v_{\rm old})-D(c_{\rm old}v_{\rm old})\), of
degree at most six and zero at the three old
copies. Thus it is in \(BP_3\), already available;
multiplication by \(c\) attaches one leaf to the
root. The degree-six difference between \(Z(Av)\)
and \(N Z(v)\) is similarly
\(J_cD(v_{\rm old})-D((Av)_{\rm old})\).
It vanishes at the old copies by the actual
primitive and evaluation identities. This proves
(1) directly for the original vectors, with no
identification of two physical stages.

If the rank stalls from \(m\) to \(m+1\), the
space \(Z_m\) is \(X\)-invariant and \(N\)-invariant.
It contains \(B\), nonzero at every new numerical
label. The real Lagrange projectors in \(X\) applied
to \(B\) give the indicators of every numerical
clock. Thus the rank is at least the number of
distinct new labels. With at most one pair, if
the rank is still not full, \(Z_m\) must be
exactly the space of vectors constant on each
numerical clock.

## A scalar-only causal compression of a stall

If such a proper stall occurs with \(m\le11\),
the original order tests imply that \(D_0,D_1,D_2\)
all kill this numerical clock space. These are
the true \(D_j=M(wX^j)-wJX^j\), \(M=N^T\) in
reverse ordering, and the order \(14\) permits
\(D_j\) on \(Z_{13-j}\).

Let \(E_\#\) duplicate a scalar value to all
physical rows of its label (use forward
ordering for this argument). Invariance of
that space gives a uniquely defined numerical
\(\bar N\) with \(NE_\#=E_\#\bar N\). Order
the labels by **first physical forward occurrence**.
At its earliest row, every coefficient to a
label first occurring later is zero by literal
forward causality. Because the numerical result
is constant at copies, this particular row can
be used to compute the entire induced row, so
\(\bar N\) is lower triangular in this ordering.
This is only a transport of scalar input
vectors, not a claim that every tree profile
survives merging.

Put \(\bar w=E_\#^T w\) and use the pooled
physical scalar rule as is. Then
\[
 E_\#^T N^T(wX^j)=\bar N^T(\bar w\,\bar X^j).
\]
Thus scalar pooling of the three \(D_j\) tests
gives three zero scalar defects for the induced
reverse lower triangular transpose \(\bar M\).
Some pooled new weight is live: otherwise
ordinary quadrature of the nonnegative
polynomial \(B^2\), zero at all weighted old
copies, would contradict its positive integral.

For any causal reverse transpose with
\(D_0=D_1=0\) on such distinct numerical
clocks, inspect the first live weight.
Its scalar equations force the clock to
be zero: its self equals \(X_i\) by \(D_0=0\)
and satisfies \(X_i^2=X_i^2/2\) by \(D_1=0\).
At the first live proper clock \(X_j\ne0\),
there is no earlier live proper weight, so the
linear scalar test fixes the self to \(X_j/2\)
and the original quadratic defect equals
\(w_jX_j^3/6\ne0\). Such a proper live clock
exists in the stalled application: otherwise
the scalar polynomial \(X B^2\), of degree
seven, has zero weighted sum and positive
integral. This contradicts the pooled
\(D_2=0\). In particular the argument does
not divide by a zero individual or zero
pooled weight.

## Exact ranks, normalization, and diffuse flags

The initial rank is \(\dim Z_8=8\).
If the number of new rows is at most eleven,
either \(Z_{11}\) is full or one of the three
intervening increases would stall below full.
The latter has just been excluded. If full,
the three original \(D_0,D_1,D_2\) are zero
and the very same first-live argument (on the
physical rows) is a contradiction. This proves
the scoped twelve-row lower bound.

If there are twelve new rows, the same argument
across four increases gives \(Z_{12}\) full
and hence the **original** \(D_0=D_1=0\).
There is again a first live proper weight by
the \(X B^2\) test, and it gives
\(G=D_2\ne0\). This forces \(Z_{11}\) to have
rank at most eleven. Strict growth before
full, together with \(\dim Z_8=8\), now
gives the exact five ranks claimed above.
The lower laws therefore have not been
assumed as a normalization.

For the following diffuse description suppose
there is a unique reverse-zero clock and
the possible repeat is proper. Even if
some physical weights vanish, the first-live
argument makes the zero-clock weight live
and earlier weights zero. Causality gives
\(G(0)=0\) at that physical row. Bush
residuals and \(U\) give the full scalar
polynomial band \(BP_7\) in \(Z_{11}\),
since the degree-five decoder does not
touch the top coefficients. Therefore
\(G\perp BP_7\). On \(k\) proper numerical
labels, if the true \(G\) pools do not all
vanish, then at least nine such pools are
nonzero by the Vandermonde moments. The
exact leading-cardinal formula gives
\[
     B(x)\sum_{i:X_i=x}G_i
            =\lambda(x)/L'(x),\qquad \deg\lambda\le k-9 ,
\]
with \(L\) the proper hull. Indeed the
right-hand family annihilates \(P_7\) and
has precisely the null-space dimension
\(k-8\). Thus the degree is at most two
in the distinct case, at most one with a
proper repeat. In the distinct case \(G\ne0\)
ensures this is the diffuse branch.

Write \(W_m=Z_m^\perp\). By (1) and the exact
ranks, in this diffuse branch
\[
        W_{11}=\langle G\rangle,\quad W_{10}=G P_1,\quad
        W_9=G P_2,\quad W_8=G P_3 .
\]
Indeed the successive clock multiples lie
in those spaces and are independent on
the nine distinct live pooled labels.
Hence the original
\(D_3,D_4,D_5\) lie in \(GP_1,GP_2,GP_3\)
respectively, and the original \(MG,M(XG),M(X^2G)\)
lie in the same successive spaces by (1).
This forces the stated rank-four vector
laws. Normalized raw height laws further
need live individual weights wherever
a row is divided; zero-weight stages have
not been discarded here. At a repeated
label where \(\lambda=0\), \(G\) may still
have a genuine vertical component; the
formula concerns true pools and does not
divide that physical pair by \(\lambda\).
Pure vertical \(G\) with all pools zero
does not give the stated cyclic flag,
although the ranks and \(D_0,D_1\) conclusion
still hold.

## Replay

The exact replay pins the actual initial rank
theorem and checks the scalar compression with
two genuinely different physical rows at one
label, plus the strictly positive original
quadrature test polynomials. The analytic proof
does not require the example block to have
ordinary order fourteen.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
