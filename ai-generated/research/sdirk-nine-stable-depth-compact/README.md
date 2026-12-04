# Compact eleven-layer L-stable SDIRK methods of order nine

There is a **37-stage real-algebraic** L-stable strict SDIRK method of exact order nine and a **47-stage rational** one. Both use the common diagonal \(10/83\) and attain [the sharp eleven sequential layers](../sdirk-nine-stable-depth/README.md). They replace the earlier 488-stage witness as physical-stage upper bounds for either A-stability or L-stability. The ordinary 13-stage lower bound still applies; the minimum stage count under either stability constraint is not known. The rational designation refers to the coefficients, not to the scalar domain used to test stability.

## Tableau construction

Use either the five Gauss nodes on \([0,1]\), in increasing order, or the nine nodes \(0,1/8,\ldots,1\). Let \(G\) and \(\mathbf w\) be their collocation matrix and quadrature weights, let \(\gamma=10/83\), and put \(B=G-\gamma I\). For an explicit specification of the algebraic numbers in the Gauss case, put \(r=\sqrt{70}\), \(a=\sqrt{63(35+2r)}\), and \(b=\sqrt{63(35-2r)}\), taking positive square roots. The nodes are
\[
 \frac{1-a/63}{2},\quad \frac{1-b/63}{2},\quad
 \frac12,\quad \frac{1+b/63}{2},\quad \frac{1+a/63}{2}.
\]

Start with one stage \(Y^{(0)}=y+h\gamma f(Y^{(0)})\). For \(k=1,\ldots,8\), retain the first \(\min(k+1,s)\) collocation nodes, where \(s\) is the total number of nodes. Let \(\mathbf D^{(k-1)}\) be the vector of derivatives at the old sweep evaluated at all \(s\) nodes by Lagrange interpolation from its retained nodes, constant for the initial stage. At the retained indices use
\[
 Y_i^{(k)}=y+h(B\mathbf D^{(k-1)})_i+h\gamma f(Y_i^{(k)}).
\]
Write \(F_k=\mathbf w^\top\!\mathbf D^{(k)}\). Let \(Z\) be the first stage of sweep eight and write its row as \(Z=y+hU+h\gamma f(Z)\). Append the two stages
\[
 \begin{aligned}
 X&=y+hU+h(F_8-F_7)+h\gamma f(X),\\
 V&=y+hU+h(f(X)-f(Z))+h\gamma f(V).
 \end{aligned}
\]
Use the output \(y+hF_8+h\alpha(f(X)-f(Z))+h\beta(f(V)-f(Z))\), where
\[
 \alpha=-\frac{93856580962030960}{47594230181819111},\qquad
 \beta=-\frac{554804182763150300}{3950321105090986213}.
\]
Every row has the common diagonal and strict dependence only on earlier stages. The layer sizes before the appended pair are \(1,2,3,4,5,5,5,5,5\) and \(1,2,3,4,5,6,7,8,9\), respectively. Each last stage adds one row and at most one layer. The exact replay also computes the dependency depth ending at nonzero output weights and obtains eleven for both.

## Why the compression preserves order and stability

Compare each retained stage to the corresponding stage of the full collocation corrector. The corrector has stage order at least \(s\), so through degree \(k-1\) its derivative series is a polynomial in the node of degree at most \(k-1\) whenever sweep \(k-1\) is not full. Its retained \(k\) nodes reproduce that polynomial. On a full sweep there is nothing to interpolate. Hence reconstructing the preceding derivatives gives the full corrector derivatives with error \(O(h^k)\) if the preceding retained stage errors are \(O(h^k)\). Multiplication by \(hB\), and solution of the common diagonal stage equation, give error \(O(h^{k+1})\) at the next retained stages. The initial stage has \(O(h)\) error, so the induction applies to all eight sweeps. The quadrature output of the full corrector has order at least nine (for the rational nodes the degree-eight interpolatory rule is exact through degree nine by symmetry). It follows that \(y+hF_7\) and \(y+hF_8\) have order at least eight and nine. Since \(F_8-F_7=O(h^8)\), the two corrections to the output cannot change the conditions through order nine. The separate exact rooted-tree replay verifies all these conditions directly.

For scalar stability, set \(v=z/(1-\gamma z)\). The outputs of sweeps seven and eight have stability polynomials in \(v\) of degrees at most eight and nine, and their difference is \(\mu_8 v^9\) by the order identities, where
\[
 \mu_8=\sum_{j=0}^8
   \binom{8}{j}\frac{(-\gamma)^{8-j}}{(j+1)!}
 =-\frac{986961204857}{116758829314087885440}.
\]
The two corrections to the output contribute \(\alpha\mu_8v^{10}\) and \(\beta\mu_8v^{11}\). The values of \(\alpha,\beta\) select exactly the already-certified scalar function with denominator \((1-\gamma z)^{11}\), numerator coefficient 3 at degree ten in \(\gamma z\), and zero coefficient at degree eleven. Thus the A- and L-stability proofs for the earlier scalar function apply unchanged. Both tableaux fail the same order-ten chain condition, proving exact order nine.

## Exact replay

Use Node.js. `exact.js` constructs the tableaux entry by entry, proves the triangular/depth assertions, checks all 486 rooted-tree identities for each, and reconstructs the full stability numerator. It evaluates equalities with integer arithmetic in the radical algebra and maps those identities to the specified real roots; no floating-point approximation certifies equality. The separate `modular.js` rebuilds the real-algebraic design over primes 211 and 269. This is a mathematical and exact arithmetic certificate, not a Lean formalization.

    sha256sum -c SHA256SUMS
    set -o pipefail
    for n in weights exact modular; do
      node "$n.js" | cmp - "$n.expected.txt"
    done
    node target.js
