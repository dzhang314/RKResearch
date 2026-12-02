# In the compensated F10 topology the four forward output sites are forced

The [literal four-contact, two-mean F10 bank](../erk12-f10-four-contact-two-means)
does not need an extra hypothesis restricting its ordinary forward
weights to the four fused contact stages. In the already specified
compensated architecture, **ordinary order at least seven** forces
that restriction on the original physical weights, even if signed.
This is not an order construction or a bound by itself.

## Assumptions

Use the two original polynomial corrections of the F10 bank, with
the same guarded F8 source ranks and contacts. In its natural
unscaled units the first two decoders are \(D_8,D_9\); the third is
\(D_{10}\). The two appended forward rows are \(I_\sigma D_8\)
and \(I_z D_9\). Their correction polynomials, normalized at their
new clock, are the nonzero multiples of
\[
 P_*=\bigl(X^2(X-1)^2(X-\sigma)\bigr)',\qquad
 Q=\bigl(K_3^2(X-z)\bigr)',\qquad K_3=X(X-1)(X-\sigma).
\]
The four literal contacts are \(0,1,\sigma,z\), or a common
nonzero dilation. The original F8 size-six discrepancies contain
\(P_*\), and together with the through-five-child size-seven
discrepancies span \(X(X-1)\mathcal P_4\). These are actual earned
source identities of the earlier bank. The first projection
maps this joint span onto \(K_3\mathcal P_3\), which contains \(Q\);
the second then projects onto \(K_4\mathcal P_2\),
\(K_4=K_3(X-z)\). The true physical rank through five is eight,
and the decoder evaluates at each of the four contacts as the
literal selector row, on arbitrary inputs.

The arbitrary strict suffix with physical clock column \(X\),
evaluation \(E\), and strict block \(B\) has the stipulated
attachment \((I_X-BE)D_{10}\). One may have already performed the
four literal fusions: absorb their weights at the corresponding
original rows, and regard \(B\) as acting on the remaining raw
receivers. Otherwise lift those same coefficient rows with
zero-tap raw copies and redirect their repetitions into the
actual rows. We allow completely arbitrary ordinary coefficients
on the ten original rows.

## Proof

The aim is to identify the original physical output row \(b_F\).
Write \(\lambda\) for the new output masses and let
\(\mu(p)=\int_0^1p-\sum_i\lambda_i p(X_i)\) on \(\mathcal P_6\)
in the actual physical units. No through-six scalar moments are
initially asserted. For each through-five rooted derivative
profile \(\Phi_t\), the decoder equals its nominal polynomial
\(g_t\). The compensated suffix also has its true nominal
values, by strict causality: given a lower actual child, \(BE\)
cancels the suffix tap and the first attachment term supplies its
exact primitive. The same argument makes each suffix value
truthful on every size-six profile and on each size-seven
profile whose immediate children have size at most five.

For the through-five tests, exact ordinary order gives
\(b_F\Phi_{t,F}=\mu(g_t)=\mu D_{10}\Phi_{t,F}\).
The two explicit contrasts
\[
 \chi_1=e_9^{\mathsf T}-\mathrm{ev}_\sigma D_8,\qquad
 \chi_2=e_{10}^{\mathsf T}-\mathrm{ev}_zD_9
\]
are padded to the ten coordinates. They vanish on all these
physical profiles; their final coordinate pivots are independent.
Since the through-five physical rank is eight, necessarily
\[
             b_F=\mu D_{10}+\alpha_1\chi_1+\alpha_2\chi_2.
\]
There is no assumption on the scalar weights or the rank of the
flattened suffix in this deduction.

On the eligible size-six and size-seven profiles put
\(h_j=g_t-D_j\Phi_{t,F_j}\) for \(j=8,9,10\). Their genuine
new forward points are truthful on these profiles.
Consequently the contrasts evaluate to \(h_8(\sigma)\)
and \(h_9(z)\). By truthful suffix values the exact ordinary
test gives
\[
             \mu(h_{10})=\alpha_1h_8(\sigma)+\alpha_2h_9(z).
\]
Apply this to the actual size-six linear combination
\(h_8=P_*\): its projections \(h_9,h_{10}\) are zero,
but \(P_*(\sigma)\ne0\). Hence \(\alpha_1=0\).
Apply next to an actual eligible combination with \(h_9=Q\).
Its projection \(h_{10}\) is zero, but \(Q(z)\ne0\),
so \(\alpha_2=0\). It follows from the remaining eligible
profiles that \(\mu\) annihilates \(K_4\mathcal P_2\).
That is exactly the kernel of the four distinct contact
evaluation maps on \(\mathcal P_6\). Thus
\(\mu=\sum_{\mathrm{contact}\ c}\beta_c\operatorname{ev}_c\).
Using the literal contact selector rows of \(D_{10}\) now gives
\(b_F=\sum_c\beta_c e_c^{\mathsf T}\), as required.
All conclusions are unchanged under any nonzero common dilation
of the head with its decoder, or any guarded moving choices in the
same verified projection family.

## Replay

The exact Python replay pins the original coefficient object and
the two literal projections. Two independent rooted recursions
check the physical rank eight, full eligible source/contrast rank
five, the two projection-kill directions, and all four physical
decoder output rows without assuming suffix weights.

    sha256sum -c MANIFEST.sha256
    python3 -B replay.py | cmp - replay.log

Set RK_RESEARCH_DIR to the canonical repository research directory
when replaying elsewhere. The symbolic argument is the scope
extension; the exact example verifies its original physical rank
hypotheses. No Lean claim is made.
