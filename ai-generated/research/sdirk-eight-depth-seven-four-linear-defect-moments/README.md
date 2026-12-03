# Four linear defect moments rule out detection at depth seven

**Theorem.** Let \(A,b\) be a Runge–Kutta tableau over a characteristic-zero field, with at most ten stages, order at least eight, \(A\) lower triangular, and all diagonal entries the same nonzero \(g\). Suppose no chain of eight nonzero strict dependencies ends at a stage with nonzero output weight. Put \(c=A{\bf1}\) and \(d=2Ac-c^2\), with componentwise square. Then \(b_i d_i=0\) at every original stage. Equivalently, detecting the quadratic defect at even one output-weighted stage forces an actual eight-edge chain ending at a nonzero output.

This is a new exact proof of the **detected** seven-edge exclusion. It is not an exclusion of the undetected methods by itself, or of any method with an eight-edge path. There is no assumption of positive weights, of nonzero individual weights, or of an independently normalized reverse tableau. The [native calibration](../sdirk-eight-depth-seven-calibrated-donor-roots-native/README.md) is the input, at commit `4f782ab6d3206b46ba1f71f47833c3b0a52c8a39`, packet manifest SHA256 `08da1e2f37df4e550a2c35c1b148d565e8539651186a680fb62da194894f6de7`. Its conclusion under *nondetection* does not put the signed opening on the discrete calibration used here. The present packet is a mathematical proof and two exact original-algebra replays, not an end-to-end Lean exclusion.

## 1. The ten individual positions and the contact calculation

Assume detection. The native calibration supplies the common original ten-stage frame with heights \(0,1,1,2,3,4,5,6,6,7\), and separately supplies the true clocks \(x\) (at height 2) and \(y\) (at height 5). Partition these ten *positions*, not their weights, at the middle. For either side introduce the shifted clock \(h\), seed \(e\), strict step \(N_*\) and local quadratic \(d_*\):

* Forward, \(h=c-g,\ e={\bf1},\ N_*=A-gI,\ d_*=d\).
* Backward, \(h=1-g-c,\ e=b,\ N_*=(A-gI)^\mathsf T\), and \(d_*\) is the original signed second defect \(\mathrm{signedSecond}(A,b)\). The signed first law is \(N_*b=hb\), not a rowwise division.

Write \(Y=N_*^2e\) and \(\kappa(h)=g^2+2gh-h^2\). On either side the physical identity is \(d_*=\kappa(h)e+2Y\). In its five positions the first has shift 0, both donors satisfy \(p_B(h)=h^2-2gh+B-g^2=0\), and the two remaining singleton shifts are \(H,J=3H/2\). Here \(H=x-g\) forward and \(H=1-g-y\) backward. On the first and either donor, \(Y=0\) by the strict triangular window. No external ordering of either donor pair is used. By native calibration the forward opening is \(B_F\ne0\), while the backward opening is either 0 or \(B_R\ne0\).

For the actual five-site test row \(r\) of each orientation, the seven scalar entries before normalization are
\[
 m_k=\sum r_i e_i h_i^k\ (0\le k\le4),\qquad u=\sum r_iY_i,\qquad v=\sum r_i h_iY_i.
\]
The scalar integral implementation multiplies this entire vector by the same nonzero integer \((8!)^2\). All following contact reads are homogeneous of degree one in it. The support of \(r\) lies in the five indicated positions; a site with \(r_i=0\) need not be removed. See the [literal bank and reverse identities](../sdirk-eight-depth-seven-bilateral-five-site-square-native/README.md), particularly the modules `SDIRK8FiveBankWindows`, `SDIRK8FiveJetWordTransfer` and `SDIRK8DelayedSignedOpening`.

At a singleton with shift \(h=H\) or \(J\), write \(j\) for the *other* singleton shift and set
\[
 D=hp_B(h)(h-j),\quad M_j=m_4-(2g+j)m_3+(2gj+B-g^2)m_2-(B-g^2)jm_1,
 \quad C=(h-j)M_j .
\]
The polynomial \(t p_B(t)(t-j)\) vanishes on all test positions but the indicated singleton, so \(M_j=r_i e_iD\). Likewise \(v-ju=(h-j)r_iY_i\). Multiplying the true formula for \(d_{*,i}\) now gives
\[
 C d_{*,i}=\bigl(C\kappa(h)+2D(v-ju)\bigr)e_i .
\]
These are identities before any division, even if a clock collides or an individual weight vanishes. At each singleton in **each of the four actual algebra cases** the archive supplies an explicit inverse of \(C\) in the original algebra (and checks the resulting value \(q\)). Thus \(d_{*,i}=q e_i\). The values for the source and both donors are \(g^2\) and \(B\) respectively, by \(Y=0\) and \(p_B(h)=0\). No inverse of \(e_i\), \(r_i\), \(\alpha\), a donor discriminant, or a crossing tap is used.

## 2. Collapse four true residual sums to two determinants

Work in the original characteristic-zero algebra for the phase: for \(d_7(g)=0\) keep the full second coordinate \(z=x\) with \(y=x-k\) and \(z^2=(1+k)z+v_7-k\), where \(k,v_7\) are the pinned shift and product; neither root of this quadratic is selected. For \(d_{28}(g)=0\), use the pinned rational polynomial clock \(x\), \(y=1-x\), and no second coordinate. These algebras map to the actual tableau field. The generators give identities in the entire algebras, so there is no need to infer anything from a split prime, irreducibility, or the behavior of embeddings.

Let \(P(t)\) be the monic product of the six linear factors at the source and both singletons on each side (use the absolute clocks \(g+h\) and \(1-g-h\)), and the two monic donor factors
\[
 t^2-4gt+2g^2+B_F,\qquad
 t^2+(4g-2)t+1-4g+2g^2+B'.
\]
Then \(P(c_i)=0\) at every stage. The archive gives \(E,R\) of degree at most nine. At each forward position \(E\) has its recovered value and \(R=0\); at each backward position \(R\) has its recovered value and \(E=0\). For both quadratic factors these statements mean *the original polynomial remainder is exactly the asserted constant*. They do not require labeling or even adjoining a donor root. Existence follows by eight explicit linear/quadratic remainder checks for each polynomial; a Chinese remainder algorithm makes the data, but its inverses are not hypotheses of the proof.

The native signed line `weighted_quadratic_line` at the true sink gives one scalar \(\alpha\) with \(b_i d_i=\alpha d_{*,i}^{\rm signed}\) for every stage, including zero weights. Therefore
\[
 b_i d_i=b_i\{E(c_i)+\alpha R(c_i)\}.
\]
Define \(\mu_j=\sum_i b_i c_i^j\). The original bushy order conditions give \(\mu_j=1/(j+1)\), \(0\le j\le7\); the pure quadratic-defect conditions give \(\sum_i b_i d_i c_i^k=0\) for \(k=0,1,2,3\) (by `HasOrder.monomialStageDefect_moment` with \(d=1\)). For each such \(k\), reduce \(t^kE,t^kR\) modulo \(P\). Substituting the eight known moments into each degree-at-most-nine remainder gives a linear form in \((\mu_8,\mu_9,1)\); its coefficients are affine in \(\alpha\). The four rows annihilate this same **nonzero** column, so both determinants on rows 012 and 013 vanish. This implication does not divide by a moment, a weight, or a minor.

Writing the two determinants as \(A(T),B(T)\), the last step is the full identity \(U(T)A(T)+V(T)B(T)=1\), separately in each algebra with \(T\) an indeterminate. Evaluating at \(\alpha\) gives the contradiction. For either phase, with signed-zero opening both determinants are linear and \(U,V\) are constant. With the signed-live opening they are cubics and \(U,V\) are quadratic. The largest reduced rational numerator/denominator bit sizes in the Bézout pair in order (7 zero, 7 live, 28 zero, 28 live) are respectively 3355, 6539, 4676 and 9745. No conclusion is being drawn from leading coefficients alone.

## 3. Independent exact replay

`original-witness.json.gz` contains four distinct records, indexed by `d` and `zeroR`. Every original-algebra entry is given as a positive common integer denominator and two integer polynomials of degree strictly below the phase degree (the second is identically zero for the degree-28 phase). Decompressed canonical JSON is 3,760,806 bytes, SHA256 `0130aec322a249501f99c2e336114471674fe8afe6e586b517317a7adf6eb758`. Each line of each transcript explicitly identifies its signed-zero or signed-live algebra.

From a checkout containing the pinned calibration packet, Python 3 with python-flint (checked with 0.9.0):

~~~sh
p=ai-generated/research/sdirk-eight-depth-seven-four-linear-defect-moments
tmp=$(mktemp -d)
python3 -Bu "$p/generate.py" --repo "$PWD" --output "$tmp/original-witness.json.gz" >"$tmp/generate.txt"
diff -u "$p/generate-exact.txt" "$tmp/generate.txt"
cmp "$p/original-witness.json.gz" "$tmp/original-witness.json.gz"
python3 -Bu "$p/direct.py" --repo "$PWD" --witness "$tmp/original-witness.json.gz" >"$tmp/direct.txt"
diff -u "$p/direct-exact.txt" "$tmp/direct.txt"
(cd "$p" && sha256sum -c SOURCE-SHA256SUMS && sha256sum -c SHA256SUMS)
~~~

The generator uses quotient-polynomial Euclid and interpolation, shifting each interpolation polynomial and reducing it modulo \(P\), then an extended gcd over the original algebra. The independent direct checker imports none of the generating code. It builds the two-coordinate multiplication law separately, integrates every needed scalar word from the constant one, verifies all four contact inverses in each case, checks 24 linear and quadratic factors for \(P,E,R\), and independently rebuilds the four rows by a three-step *moment recurrence* for \(\mu_{10},\mu_{11},\mu_{12}\). It checks the affine-entry determinants at four distinct scalars (degree at most three), then verifies **every coefficient** of the displayed polynomial Bézout identity. Neither route uses any modular diagnostic.
