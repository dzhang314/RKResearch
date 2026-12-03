# Two exact three-contact F9 heads with one true primitive mean

The guarded moving dense-five forward family has two real choices
with **actual size-six source rank two, but primitive-mean rank
one**. Both retain all three literal strong contacts on arbitrary
input. This gives different 19-stage candidate geometry
\(F9+13-3=19\): after three physical fusions there are ten raw
appended coordinates, not the nine of the closed two-mean F10
chart. This packet constructs only the nine-row forward bank,
not an order-twelve suffix or a new stage bound.

## 1. Exact rank loss and real branches

Start with the original variable guarded
[eight-row dense-five decoder](../erk12-twenty-f8-dense-five-regular)
and the [first actual contact correction](../erk12-f9-two-independent-sixth-means).
Normalize its old truthful horizon to one. Set
\[
 a=\frac{12\Theta^2-45\Theta+40}{15(\Theta-2)^2},\quad
 b=\frac2\Theta,\quad v=\Theta a,\quad
 \omega=\frac{v^3(3v^2-15v+20)}{16},
 \qquad \Lambda(f)=f(a)-\omega f(b),
\]
and \(g_j=(X^{j+2}(X-1)^2)'\) for \(j=0,1,2\).
The first corrective contact is
\(\sigma=\Lambda(g_1)/\Lambda(g_0)\). The true size-six
primitive-mean rank drops precisely when
\(\Lambda(g_1)^2-\Lambda(g_0)\Lambda(g_2)=0\):
the two evaluations of primitives on \(X(X-1)\mathcal P_3\)
are independent, and their joint kernel is spanned by the
\(g_j\) combinations with \(I_\sigma=0\).
For clarity, \(I_1=0\) cuts this space to
\(\operatorname{span}(g_0,g_1,g_2)\). There an element
has \(I_\sigma=0\) precisely when its three coefficients
annihilate \((1,\sigma,\sigma^2)\), because
\(I_\sigma g_j=\sigma^{j+2}(\sigma-1)^2\).
The restricted \(\Lambda\) is proportional to this
row exactly at the stated determinant zero.
The nonzero \(I_1\) mean can already be seen on the
actual F8 source space by subtracting a multiple of
\(g_0\) from \(X(X-1)\). The projection to F9 preserves
both means.

The replay factors the determinant exactly:
\[
 \frac{(\Theta-1)(3\Theta^2-15\Theta+20)^3
       (12\Theta^2-45\Theta+40)^4
       (12\Theta^3-75\Theta^2+160\Theta-120)^2}
      {64072265625\,\Theta^2(\Theta-2)^{19}}\;P_6(\Theta)
\]
where
\[
 P_6=48\Theta^6-600\Theta^5+3115\Theta^4-8490\Theta^3
                       +12650\Theta^2-9600\Theta+2800.
\]
The quadratic of degree two with negative discriminant has
no real zeros; the next quadratic and cubic are precisely
the already forbidden \(v=0\) and \(v=2\) cases. The factor
\(\Theta=1\) is not a physical opening: a stored decoder
pivot vanishes, and 24 original rational array denominators
vanish there. The irreducible sextic has exactly two real
roots in the disjoint rational brackets in \(\texttt{guards.py}\).
The following values only indicate their sizes:

| \(\Theta\) | actual relative contact \(\sigma\) | actual mean ratio \(I_\sigma/I_1\) |
|---|---|---|
| 0.72681814140419 | 3.20410928993760 | 24.78842480195589 |
| 2.32880475896833 | 0.31209921682149 | 0.04034140966961 |

The exact field substitutions give
\(\Theta'=\Theta\sigma\) for the other real root,
\(v(\Theta')=v(\Theta)\), \(\sigma(\Theta')=1/\sigma\),
and the two mean ratios are reciprocal as well.
All eight original pivots and all original coefficient
denominators, \(\Lambda(g_0)\), and the distinct nonzero
contact and literal-correction divisors are verified in the
whole sextic field, hence on both real embeddings. No
floating-point interval is used for those algebraic guards.

## 2. Literal folds and actual H6 directions

Let \(D_8\) be the normalized eight-row decoder and
\(P_*=g_1-\sigma g_0\).
Append the true strict ninth row \(I_\sigma D_8\), and use
\[
  D_9=D_8+\frac{P_*}{P_*(\sigma)}
                 \bigl(e_9^{\mathsf T}-{\rm ev}_\sigma D_8\bigr).
\]
The primitive of \(P_*\) is \(X^2(X-1)^2(X-\sigma)\), so
the correction integrals vanish at \(0,1,\sigma\), and
\(P_*(\sigma)=\sigma^2(\sigma-1)^2\ne0\).
The actual nine rows are strict and distinct. At each of
these three clocks the decoder evaluation is the correct
literal coordinate and its primitive the corresponding
original padded row. Thus any appended zero-tap contact
copy can literally redirect into its old row and sum its
output weight; this is not just agreement through order
six. A common nonzero scaling preserves all three folds.

The original size-six discrepancy space remains
two-dimensional. It contains the explicit true
zero-primitive direction
\[
                  d=(K_3^2)',\qquad K_3=X(X-1)(X-\sigma).
\]
Indeed any nonzero zero-mean source in the space has its
primitive and derivative zero at each of the three contacts;
its primitive degree is at most six, so is proportional to
\(K_3^2\). The literal exact source replay verifies that
\(d\) and the degree-four source stored as \(\texttt{mean}\)
span the entire actual \(H_6\), with \(I_1(\texttt{mean})=1\).
It directly verifies every mean is on the stated rank-one
line, and also the actual unary-parent contact evaluations.
The decoder never substitutes a nominal third source for
this true missing mean.

The two independent rooted reductions, one direct forest
multiset and one leaf graft in size-normalized weights,
check all 17 dense-five inputs, all 20 actual size-six
sources and the 28 eligible size-seven sources. They
verify physical cumulative profile ranks 8 and 9 through
sizes five and six, and the actual eligible cumulative
source ranks \(4,5,6,7,8\) through eligible sizes seven to
eleven. By their earned degrees and contact zeros those
eligible spans are \(K_3\mathcal P_{n-4}\) through each
size \(n=7,\ldots,11\), on both real embeddings.

## Replay

With Python 3, SymPy, and python-flint:

    sha256sum -c MANIFEST.sha256
    python3 -B build.py | cmp - build.log
    python3 -B guards.py | cmp - guards.log
    python3 -B profiles.py | cmp - profiles.log

Set RK_RESEARCH_DIR to the canonical research directory
when replaying outside the repository. All coefficients
of \(\texttt{literal.json}\) are ascending rational power
coefficients in \(\Theta\) modulo \(P_6\), including the
strict rows, decoder, exact zero-mean source and meanful
direction. These are exact real forward entrances, not
ordinary higher-order methods or a Lean verification.
