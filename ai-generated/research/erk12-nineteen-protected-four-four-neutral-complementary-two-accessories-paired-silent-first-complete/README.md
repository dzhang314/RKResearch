# The first positive score cannot be a silent Q-score in the literal paired chart

**Theorem.** In the original real strictly explicit width-19 ordinary order-twelve protected neutral complementary four/four chart, assume the [literal invariant contrast and early raw pairs 4/5 and 6/7 at the two positive \(Q\)-roots](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-paired-tail/README.md). In the strict comparison retaining the earlier literal peer, a first positive honest score at a \(Q\)-root cannot have zero signed \(\bar s\)-weight.

The [previous first-score theorem](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-paired-silent-first/README.md) rules out four consecutive scores but leaves open one intervening raw stage. We do not suppose that the comparison itself has order twelve. The necessary equations below are obtained by transporting original row identities or original weight vectors through the grades already proved to be preserved. The key new consequence is that the first-score column determines *every* scaled signed weight on the remaining five sites in terms of the single raw clock.

## 1. What the silent-first hypothesis leaves

Write \(a\) for the first positive honest forward clock and \(H\) for the other honest positive \(Q\)-stage. Write \(C,D,E\) for the honest positive \(P\)-stages in increasing stage order. The preceding result gives \(a= c_{12}\), then \(I,C,H\) in some order at 13–15, then \(D,E\) at 16,17. Here \(I\) is the only remaining raw. Original 18 is omitted by the literal comparison, while original 19 is its literal terminal. Set
\[
 s_j\coloneqq 1-c_j,\qquad (s_H,s_C,s_D,s_E,s_I)\coloneqq(t,u,y,x,z).
 \tag{1}
\]
The four positive fixed clocks are distinct. The movable raw clock differs from all four: the two nondirty raw coordinates at each \(Q\)-accessory have already occurred in the two prescribed pairs. After literal deletion there is only one dirty indicator coordinate, already physical 2 (all its nonzero amplitudes coincide, its other separated features agree, and retained fibres are full). Away from the accessories any further nondirty raw must have \(w=P(c)\ne0\), whereas \(P\) vanishes at each of the three \(P\)-scores. Equivalently, at one of these fixed scores such a further peer would have the same zero pure features as the honest stage, contradicting full retained rank. This reasoning does **not** forbid \(z=0\).

Let \(\Omega\coloneqq\bar\omega/\ell\), where \(\bar\omega=hA\iota\) is the actual relay and \(\ell=1-c_{18}\ne0\). By the original silent-first theorem, \(\Omega_a=\Omega_H=0\), \(\bar s_H\ne0\), while \(\Omega_I\ne0\). In fact \(\Omega=\bar s H_1\) for a nonzero affine function of the reflected clock; its root must be \(t\) because of the reading at \(H\). Absorb its nonzero slope into \(\bar s\), obtaining a row \(S\) with
\[
                  \Omega_j=S_j(s_j-t).                          \tag{2}
\]
Each honest \(P\)-score has nonzero \(S\)-read: the [pooled signed Cauchy function](../erk12-nineteen-full-spread-neutral-head-census/README.md#2-nonzero-signed-reads-and-the-proper-cauchy-identity) has a nonzero simple residue there; no nondirty raw can contribute there, and the separated dirty indicator has zero signed read. At the terminal, both \(S\) and \(\Omega\) vanish.

Scale coordinate \(I\) by \(\Omega_I\) and all other coordinates by one (matrix entries transform by \(A'_{ij}=\sigma_i\bar A_{ij}/\sigma_j\), rows by division by \(\sigma_j\)). Hereafter use \(S,\Omega\) for the scaled rows; hence \(\Omega_I=1\) and \(S_I=1/(z-t)\). All indicated divisions are now by physically nonzero quantities.

## 2. The first-score moments determine the signed weights

The genuine grade-six selector of the previous proof, divided by its nonzero value \(F'(a)\), has retained support only at \(a\) and the terminal, and equals one at \(a\). Its unary advance gives the scaled \(a\)-column up to the terminal, with known values at \(H,C,D,E\):
\[
 K_j\coloneqq\frac{JF_a(c_j)-G(c_j)JF_a(a)/G(a)}{F'(a)},
 \quad F_a(X)\coloneqq F(X)/(X-a),\quad G\coloneqq JF .       \tag{3}
\]
Here \(F\) is the monic polynomial on zero and the five positive interior nodes, and \(J\) is integration from zero. In particular \(K_H,K_C\ne0\), checked in the fixed field. Let \(K_I\) denote the unknown **scaled** reading. The original \(hA\) annihilates grade eight, so both \(\Omega\) and its first clock multiple annihilate this grade-seven advance. The signed row \(S\) annihilates it as well because the original annihilator of grade seven is \(K+ s\mathcal P_2\). These pairings transport exactly, including the first clock multiple. In each equation the terminal contribution is zero.

The folded ordinary adjoints give the [known final weights](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-paired-tail/README.md#2-the-real-reflected-relay-fixes-both-last-honest-reads)
\[
 \Omega_D=\beta_Dy^2(y/x-3/2),\qquad \Omega_E=-\beta_E x^2/2,
 \tag{4}
\]
where \(\beta_j\) is the positive Lobatto output weight and \(\beta_I=0\). Subtract \(z\) times the zeroth \(\Omega\)-moment from its first moment and use the first-score column. The three pairings explicitly give
\[
 \begin{split}
 \Omega_C&=-\frac{\Omega_D K_D(y-z)+\Omega_EK_E(x-z)}
                     {K_C(u-z)},\qquad
 K_I=-\sum_{j=C,D,E}\Omega_j K_j,\\
 S_j&=\Omega_j/(s_j-t)\quad(j=I,C,D,E),\qquad
 S_H=-\frac{\sum_{j=I,C,D,E} S_j K_j}{K_H}.
 \end{split}                                                    \tag{5}
\]
This determines all required one-coordinate weights as rational functions of \(z\). It does not assume that \(K_I\) is nonzero.

## 3. Five genuine comparisons suffice

Use \(C_{\rm diag}=\operatorname{diag}(c_i)\). On any of the five remaining columns, after normalization, the two actual folded adjoint equations (not a claim of order for the comparison) read
\[
 \begin{split}
  \sum_{i>j}\beta_i s_i A'_{ij}
       &=\beta_j s_j^2/2+\Omega_j,\\
  \sum_{i>j}\beta_i s_i^2 A'_{ij}
       &=\beta_j s_j^3/3+2x\Omega_j/3.
 \end{split}                                                    \tag{6}
\]
The fixed tap \(A'_{E,D}\) follows from the first equation and satisfies the second. For a column among 13–15 subtract the internal contributions of the same three sites, then solve (6) for its taps to \(D,E\), since \(\beta_D y,\beta_E x,y-x\ne0\). Thus **all taps between the five sites are affine in the three strict internal taps among 13–15**, with coefficients rational in \(z\).

To restrict those three taps, use the following original annihilators. The original fourth and fifth integrated-by-parts rows \(b^\top(I-C_{\rm diag})^{m-1}A-b^\top(I-C_{\rm diag})^m/m\), \(m=4,5\), annihilate grades seven and six, respectively: on a rooted weight vector of degree at most \(11-m\) this is the ordinary order identity obtained by integration by parts, of total order at most twelve. The exact annihilators are \(K+s\mathcal P_2\) and \(K+s\mathcal P_3\). The corresponding folded rows remain in \(S\mathcal P_2,S\mathcal P_3\): folding eliminates \(K\) and subtracts only a scalar multiple of \(\bar\omega\in S\mathcal P_1\), since \(\iota\pi=1-\mathbf e_{18}h/h_{18}\). Also \(\Omega A'\in S\mathcal P_2\) by the genuine \(hA^2\)-membership in the grade-seven annihilator (the same folding identity). In these rows the terminal is not omitted artificially: the factors \(s_{19}=0\), \(\Omega_{19}=0\) make its contributions vanish.

Concretely, denote the two integrated-by-parts readings at \(j\) by
\[
 r_m(j)\coloneqq\sum_{i>j}\beta_i s_i^{m-1}A'_{ij}-\beta_j s_j^m/m.
 \tag{7}
\]
For \(\Omega A'\) and \(r_4\), divide each reading by its nonzero \(S_j\); subtract the quadratic interpolating the normalized readings at \(I,D,E\) and evaluate the differences at \(C,H\). For \(r_5\), subtract the cubic through \(I,C,D,E\) and evaluate at \(H\). These are five necessary affine equations, ordered as follows:
\[
 (0,1,2,3,4)\ \longleftrightarrow
 ((\Omega A')_C,r_4(C),(\Omega A')_H,r_4(H),r_5(H))
 \quad\text{after subtracting the indicated interpolants}.   \tag{8}
\]
Every four-row augmented determinant on the three tap coefficients and constant column must vanish, with no nonzero-rank assumption. Here a four-digit string denotes this determinant, and a single row denotes its constant term when its three coefficients vanish.

| Physical order of 13–15 | First required equation | Second required equation | Degrees after guarded clearing |
|---|---|---|---|
| \(C,H,I\) | row 3 | 0124 | 2,3 |
| \(C,I,H\) | 0123 | 0124 | 2,3 |
| \(H,C,I\) | row 1 | 0234 | 2,3 |
| \(H,I,C\) | 0123 | 1234 | 3,3 |
| \(I,C,H\) | 0123 | 1234 | 3,4 |
| \(I,H,C\) | 0123 | 0134 | 4,5 |

For each order and each of the fifteen fixed-clock representatives, the two polynomials have unit gcd **in the characteristic-zero degree-eight Lobatto field**. All divisions or saturations are by fixed nonzero constants, distinct-clock differences, or the physically nonzero signed weights in (2)–(5). Hence there is no admissible value of \(z\); no sign condition or finite-field inference is required. The fifteen representatives cover all 120 ordered assignments of the fixed clocks, and neither the raw clock nor an unknown tableau tap was specialized.

    sha256sum -c SHA256SUMS
    sha256sum -c PINNED_SIBLING.sha256
    set -o pipefail
    python -B certificate.py | diff -u certificate.expected.txt -

Python 3 and python-flint 0.9.0. This is a written proof and an exact arithmetic replay. The nonsilent-first literal chart and the unrestricted nineteen-stage question are not excluded.
