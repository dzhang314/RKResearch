# Nonzero cubic coupling excludes the zero terminal marker by a forward fixed triple

**Theorem.** The real nineteen-stage aligned full-spread two-escape multiclock core with \(Bv=0,\ \mu\ne0,\ \lambda\ne0\) cannot have \(N_1=0\). No backward matched chronology, sign condition on individual coefficients, or nonzero terminal multiplier is used. This is a scoped exact written proof with a small replay, not native Lean. The unrestricted real ERK12 interval remains **19–20**.

## 1. The ordinary fixed clocks leave no living origin peer

The [complementary census](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-ordinary-zero-marker-exit/README.md#1-the-original-nine-position-zero-weight-plane) gives exactly nine nonorigin zero-weight positions: literal2 and eight distinct nonzero-\(v\), \(h\)-active raw sites. Its exact product identities are
\[
 v^2=vR_3(c),\qquad
 h\odot(v-R_3(c))=(\lambda/\mu)Bw .
\]
Use “living” for a site of nonzero ordinary weight. At every living nonterminal site, \(d=v=0\). With \(N_1=0\), the true marker \(c D_5(c)-e_{19}=a d+vM_3(c)\) therefore forces its clock to lie among numerical zero and the five fixed interior roots of \(D_5\). Literal19 is at numerical one. The pooled ordinary weights on these seven labels are the exact [Lobatto weights](../erk12-nineteen-aligned-five-seven-variable-cubic-fit/README.md), by their Vandermonde uniqueness from the first seven ordinary moments. They are positive, so each label supports a living site.

On every fibre the local \(E_6\) evaluation has full rank because \(K=0\): a nonzero annihilator supported at one clock would be \(C\)-invariant. On living nonterminal sites its features reduce to \(1,w\), since \(d=v=0\). Thus at most two living sites share a label. Moreover \(Bw\) is supported at the six fixed nonterminal labels, since \(w_{19}=0\). Its first seven moments vanish by \(Bw\in\operatorname{Ann}E_6\), so every numerical \(Bw\) pool is zero. At numerical origin the literal1 features already have \(d=v=w=0\), irrespective of its weight; hence at most one other living origin can coexist with literal1 by the same local rank. Such a living site would have \(b_iw_i=0\) by the zero pool and hence \(w_i=0\), duplicating the literal1 features, impossible. Therefore literal1 is the only living origin and has the full ordinary endpoint weight \(1/42\).

There are now ten living physical sites (nine nonorigin in the census and literal1); terminal is its own living fibre. Of the six nonterminal fixed labels exactly three are doubled and three are single, and the origin is one of the latter.

## 2. The cubic roots are precisely the three single nonterminal labels

Let \(H_8\) be the hull of the eight distinct nonzero-\(v\) raw labels and write \(\mathcal H(x)=\sum_i h_i/(x-c_i)\), whose decay is \(O(x^{-11})\) by the exact lower scalar moments. The nonzero raw barycentric numerator from the census gives the Cauchy transform of \(h\odot v\) as \(\gamma/H_8\) with \(\gamma\ne0\). The pooled \(Bw\) term is zero by §1. Thus the actual product relation implies
\[
                         R_3(x)\mathcal H(x)=\gamma/H_8(x).
\]
For clarity both sides have identical simple-pole residues; their difference is a polynomial, and both sides decay at infinity because \(\deg R_3\le3\). The identity forces degree exactly three. Each root of \(R_3\) is simple and carries a nonzero actual \(h\) pool, since the right side does not vanish and \(\mathcal H\) has only simple poles. It cannot be a raw label, where \(R_3(c_i)=v_i\ne0\), or literal19, where \(h_{19}=0\); literal2 has no \(h\) either. It is therefore a nonterminal living clock.

At such a root the product identity and \(\lambda\ne0\) force \(b_iw_i=0\) at every living peer there, hence \(w_i=0\). Two living peers would again duplicate the local \(1,w\) features, so each root is a single nonterminal label. All three such labels are exhausted. In particular \(R_3(0)=0\), and its other two physical roots \(\eta,\zeta\) are distinct fixed interior labels.

## 3. The actual first six force a forbidden forward triple

The original [uniform-origin fit](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-uniform-origin-echo/README.md#1-the-paid-early-rows-and-the-forced-echo) applies for any \(\lambda\) and \(N_1\). It gives \(t=c_3\ne0\), \(S=c_6/t\notin\{0,1,2\}\), and the true normalized cubic
\[
 \frac{R_3(tX)}{v_3}=\frac{X[(S-4)X^2+6X-2S]}{2-S}.
\]
Its actual degree is three, so \(S\ne4\). The nonzero roots \(\eta/t,\zeta/t\) satisfy
\[
 (S-4)(\eta+\zeta)=-6t,\qquad (S-4)\eta\zeta=-2S t^2 .
\]
Eliminating \(S-4\) gives \(3\eta\zeta-4t(\eta+\zeta)+6t^2=0\). Equivalently the three labels \(r=2t,\eta,\zeta\) satisfy
\[
                       3 r^2-4r(\eta+\zeta)+6\eta\zeta=0 .
\]
Literal5 is living at \(2t\), so \(r\) is fixed interior; its distinct same-clock raw4 has \(v_4\ne0\), so \(R_3(r)\ne0\). Thus \(r,\eta,\zeta\) are three distinct fixed interior roots. At 113 their common fixed polynomial retains full degree and splits into five distinct nonendpoint roots. Every characteristic-zero ordered distinct triple reduces to one of the sixty tested triples at a common place (monic normalization gives integrality, and the simple distinct reductions preserve distinctness). Every numerator is nonzero there, contradiction.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
