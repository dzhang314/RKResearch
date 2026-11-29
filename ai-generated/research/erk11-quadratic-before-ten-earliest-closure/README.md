# The earliest-denominator exception is impossible when the penultimate clean is before ten

**Real result.** In the maximal all-live rank-two nonhalf \(N=10\)
quadratic chart with seven distinct active clean clocks, with \(v\)
at physical row 11 and \(u\) at any physical row at most 9, the
exceptional earliest denominator \(E=0\) is impossible. No adjacency
between \(r,s\), or between \(s,u\), is assumed. This includes the
previously untreated \(u=9,s\le7\) schedules. The whole real
17–18 stage interval is unchanged.

Two exact width equations below apply also on generic \(E\ne0\).
When the first two nonorigin clean rows are literally 6 and 7,
a third independent support probe supplies a pivot-free width
determinant; it covers **both** \(u=8\) and \(u=9\). No nonzero
forward residual or normalization at \(t=3/4\) is needed for these
physical identities.

## 1. Normalize two actual clean-only backward inputs at the last charge

Use \(v=c_{12}=1-ty\), \(\theta=1-y\), \(K=(X-\theta)(X-1)\),
\(H=X(X-r)\), \(H_3=H(X-s)\), and the nonhalf quadratic profile \(Q\).
From the [adjusted adjoint](../erk11-quadratic-u-eight-companions/README.md),
let \(L=R_\dagger/b\) have grade four, with nominal model
\(W_d=K(v-X)(2(1-X)-y)\). It is slotwise supported on the
literal first ten. The degree-five carrier trace of \(A^*L\)
is the trace of \(\ell(C)L\) for an affine \(\ell\): the four late
carrier zeros and the last early carrier at row 10 give this
fact by the same trace argument whenever \(u\le9\). In
particular row 10 is a carrier, its literal \(L\)-coordinate is
live, and \(\ell(c_{10})=0\). Therefore
\[
 h=A^*L-\ell(C)L
\]
is supported on exactly a subset of the four actual early clean
positions with clocks \(0,r,s,u\). It is a weighted row functional
of grade five, with model \(J'=J_d-\ell W_d\),
\(J_d=\mathcal J W_d\), where \(\mathcal J\) integrates from \(X\)
to 1. This means it has the correct pairing with every actual
stage vector of grade at most five. It follows by transposing
against the grade-four \(L\) or directly against the grade-five
\(\ell(C)L\); no assertion that the backward vector is an
ordinary explicit stage is needed.

The literal grade-five selector \(V_3=U K(C)(C-v)\) has the same
four-coordinate support bound. Its weight model is
\(W_3=QK(X-v)\). Integrals in what follows have limits 0 and 1.
Define the two isolated charges
\[
 M_u=\int W_3H_3=b_u V_3(u)H_3(u)\ne0,\qquad
 M'_u=\int J'H_3=b_u h(u)H_3(u).
\]
The first equals a product of distinct active clean guards,
including \(b_u\ne0\) and \(Q(u)\ne0\); the second may vanish.
The actual row \(z=M_u h-M'_u V_3\) is supported on the literal
clean rows \(0,r,s\), because its \(u\)-coordinate cancels exactly.
Then \(A^*z\) is supported strictly **before physical row s** and
its weighted model through nominal test grade four is
\(J_\Delta=M_u J_b-M'_uJ_3\), with
\(J_b=\mathcal J J',\ J_3=\mathcal J W_3\). All these observations
remain valid at zero \(\ell\), at zero \(M'_u\), and for an
identically zero scalar affine coefficient.

The grade-four literal \(U H(C)\) has no support before \(s\),
so transposition tests the disjoint pair by applying \(z\)
to the grade-five \(A[UH(C)]\). This proves the first exact
chronology equation
\[
 Z_1(s)=\int J_\Delta QH=0.
\]
If \(r,s\) are the literal consecutive rows 6 and 7, then the
grade-four \(A(CU)\) is also zero through row 6: the origin
has \(c=0\) and the first potentially nonzero \(CU\) is at \(r\).
Its forward model is \(I_1=\mathcal I(XQ)\). Transposing the
disjoint pair applies \(z\) to the grade-five \(A^2(CU)\), so
\(Z_2(s)=\int J_\Delta I_1=0\). Their cross gives independently
of chronological \(s\)
\[
 B=\left(\int J_bQH\right)\left(\int J_3I_1\right)
   -\left(\int J_bI_1\right)\left(\int J_3QH\right)=0.
\]
In fact the combination \((\int J_3I_1)Z_1-(\int J_3QH)Z_2\)
is \(M_u B\); only the proven nonzero ordinary charge is used.

## 2. The second uniform chronology equation

Let \(I=\mathcal I(QH)\) be the model of the grade-five
\(A[U H(C)]\), which is zero through \(s\). Paired with \(h\),
its only possible actual overlap is the single clean row \(u\).
The same one-charge construction as the
[mixed-gate proof](../erk11-quadratic-s-eight-u-nine-mixed/README.md)
therefore gives
\[
 Z_3(s)=\lambda\int J'I-\mu\int J'QH_3=0,\quad
 \mu=\int I W_3,\qquad
 \lambda=\int Q^2K(X-v)H_3 .
\]
Indeed \(\mu\) reads the grade-five forward vector against \(V_3\),
\(\int J'QH_3\) reads \(h\) against the grade-five \(UH_3(C)\),
and \(\lambda\) uses the grade-ten selector
\(U Q(C)K(C)(C-v)H_3(C)\), which isolates a nonzero scalar single
charge at \(u\). The cross uses no division by either actual paired
value. This proof requires neither pair of early cleans to be
adjacent. \(Z_1,Z_2,Z_3\) are affine in the chronological \(s\):
all inputs apart from \(H_3\) use the symmetric reconstruction
\(\{s,u\}\) from the ordinary live pivot \(D\).

## 3. Replay of the exceptional width

On \(E=0\), the earlier border gives \(r=y=3/4\); keep \(t\)
as the exact variable and do not use \(t=N/E\).
With adjacency, the numerator of \(B\) and the norm of \(Z_1\)
have degrees 13 and 24 and exact gcd 1. Without adjacency, use
only the two norms of \(Z_1,Z_3\) plus their affine coefficient
cross. The three numerator degrees are 24, 30, 25, with a squarefree
common gcd of degree 20. This gcd is coprime to \(D\) and to
\(t(t-1)(t-2)(4t-3)\); no earliest or normalization singularity
is discarded as an assumption in the certificate.

At 512 directed bits the degree-20 polynomial has ten real roots.
In each box the actual two-charge cluster has strictly positive
discriminant and all evaluations needed for the replay have live
denominators. Both chronological orders of \(s,u\) are tested
without a slope pivot. Exactly 10 of the 20 orders fail a strict
literal affine equation. The other ten have distinct live effective
nodes; five fail the strict paid \(f,p_0,g\) determinant and five
have the incompatible exact effective negative counts 0 or 3,
using the [same nine-coordinate sign gate](../erk11-quadratic-s-eight-u-nine-live-closure/README.md).
All twenty are rejected. This closes the earliest exception even in
the nonadjacent chronologies, but not their generic widths.

Run `python replay.py` with Python FLINT 0.9.0 (and SymPy 1.14.0
for the imported exact helper) and assertions active. The inherited
mixed and live closure packets are needed as siblings. Portable
Lean checks the cleared charge and determinant identities. The
actual support proofs and the real replay remain separate.
