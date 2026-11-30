# A genuine late B6 same-clock echo through the actual V10 quotient

An exact real strict 20-row array has two physical rows at \(e=1/2\) that are both honest through all 37 incoming size-six shapes. The later copy reads the ordinary donor at \(57/100\) with literal coefficient one and differs from the early copy on a true size-eight profile. Despite this difference, the late profile column lies in the earlier physical column span through \(\mathcal{V}_{10}\), with an explicit nonzero scalar echo:
\[
               e_{\mathrm{late}}-e_{\mathrm{early}}-\lambda \nu
                       \quad\text{annihilates }\mathcal{V}_{10}.
\]
This equality is independently replayed on all **1,205** actual profiles. The actual stage space through size eight has rank sixteen both before and after adding the late column. Its difference from the early column is genuinely nonzero already at size eight, so neither exact cloning nor an isolated late-only coordinate is being assumed. The echo itself fails at size eleven.

The displayed ordinary output is only a diagnostic: it pays p7, ordinary8 and the higher flat conditions (912 shifted flats through eleven, 1,653 ordinary flats through twelve); a true first-Beta size-eight condition fails. The raw quotient is not yet the physical \(pA-pT_1\) of this literal, and **no ordinary order-twelve bound is claimed**.

## Exact linear-pole retained ingress

Use the [single physical B6 low bank](../erk12-beta-single-b6-rank-one-residue-ten/README.md), now with **ten** distinct ordinary sites before the extra echo row. The ordinary clocks start with \(x=e/2,\ y=e/4,\ z=7e/10\). As before the true two early incoming size-six defects can be paid by modes \(h/F,h\) with \(h=X(X-e)J\) and \(J\) the same quartic. This time \(F=X-\zeta\) is **linear**: the actual remaining \(z\) relation sets
\[
                        \zeta=5188021/16510000
\]
by interpolating the reciprocal \(1/F\) at \(x,y,z\). The first eleven actual rows retain rank eleven through size six. These identities are solved on actual shape values.

The reference \(\mu(v)=\int_0^1 X(X-e)(1-X)v\,dX\) pays through eight on the roots of \(J\). Retain six fixed ordinary sites \(x,y,z,57/100,81/100,97/100\), with nodal \(B_6\). The exact remaining four clocks solve \(V=J+\varepsilon R_3\) where
\[
 R_3\equiv-F(1-X)/(B_6 W_\mu)\pmod J,\quad
        \varepsilon=10^{-14},\quad N=B_6V .
\]
Four disjoint real brackets orient the roots; the oracle checks separation from all fixed sites and from the reference and the pole. Their physical chronology is after \(z\) and before \(57/100\). The scalar output of each ordinary row is
\[
        b_i=\frac{\varepsilon F(c_i)}
                 {c_i(c_i-e)J(c_i)N'(c_i)},\qquad
        p_i=(1-c_i)b_i.
\]
Fill the three remaining uniform moments at \(0,e,1\) as before. The single mass at \(e\) can be split between the two truly honest copies without changing lower payouts.

The carrier \(\nu_i=F(c_i)/N_{\mathrm{raw}}'(c_i)\) on the twelve *earlier* raw scalar nodes, \(N_{\mathrm{raw}}=X(X-e)N\), is zero on the six rough old axes. It kills all flat conditions through size ten: pure clock powers are paired with its degree-one numerator, and on the ordinary rows \(\nu_i h_i/F(c_i)=J(c_i)/N'(c_i)\), \(\nu_i h_i=F(c_i)J(c_i)/N'(c_i)\). Their degree-three clock moments vanish. Flat here means all children of size at most six. For the same modes the scalar \(b\) moments vanish through degree five. These identities give the asserted higher flat budgets but do not presume high nonflat order.

## Physical construction of the echo

On the eighteen rows preceding the copy, set \(g=\nu(C-e)\). Use strict later receiver corrections to impose
\[
                   g A=0\quad\text{as a full row},\qquad
           (gC) A=0\quad\text{on actual }\mathcal{V}_7 .
\]
The projected solve uses fourteen true grade-seven donor coordinates (including the four actual algebraic donor sites via the nonsingular trace pairing). Every actual row change annihilates \(\mathcal{V}_6\). Additional true null corrections choose a nonzero independent \(\nu A\) value on an actual size-seven input while preserving both equations, and force a nonzero tap of \(\nu A\) to the donor at \(57/100\). Set the physical late row \(A_{\mathrm{late}}=A_{\mathrm{early}}+\lambda\nu A\) with \(\lambda\) normalizing this tap to one. Since \(\nu\) already kills through-seven flats, \(\nu A\) kills all actual through-six inputs by unary grafting, so the two copies truly remain honest through six.

To prove the full claimed echo, any nonflat tree through ten has one child \(u\) of size at least seven. Its other children have total size \(k\le2\); on the support of \(\nu\) their normalized product is literally \(C^k\). The late-minus-early value is \(\lambda |u| e^k\,\nu AF_u\), whereas the proposed echo is \(\lambda |u|\,\nu C^k AF_u\). These agree for \(k=0\) directly, for \(k=1\) by the full row \(gA=0\), and for \(k=2\) by the graded \(gCA\) equation on \(F_u\in\mathcal{V}_7\). The flat case was already established. This proves the exact quotient through ten. The independent raw replay finds the first actual column difference at the unary parent of the six-leaf bush, with value about \(2.52100837\cdot 10^{-5}\), and a first echo failure at size eleven.

The final strict endpoint is attached by \(A_{20}=(p-\sum_{i<20}b_iA_i)/b_{20}\), after the exact split at \(e\), so \(bA=p\) literally on all physical columns. All scalar moments and its actual honest through-six reads are explicitly checked.

## Replay

Use Python 3, SymPy, python-flint and the adjacent single-B6 arithmetic packet:

~~~sh
python3 -B echo.py
python3 -B emit.py
python3 -B replay.py
sha256sum -c MANIFEST.sha256
~~~

The decompressed exact row literal has SHA-256 **ef21540d01cd76fabd7402924beae11b1b2b9b9c8802f7ab03e6df48d8ed7748**. The independent replay uses the literal raw chronology, Newton sums, and separately generated leaf-graft shapes; it also checks the exact full \(gA\) and projected \(gCA\) equations without invoking their solver.
