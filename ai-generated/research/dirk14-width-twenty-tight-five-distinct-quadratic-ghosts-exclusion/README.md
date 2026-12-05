# Five distinct quadratic-defect ghost clocks are impossible at the tight nonterminal edge

**Theorem (real, scoped).** Consider an original real ordinary lower triangular 20-stage order-fourteen Runge–Kutta tableau with \(\dim E_6=14\), \(b_s\ne0,c_s\ne1\). In the [remaining tight five-ghost geometry](../dirk14-width-twenty-tight-quadratic-five-ghost-reduction/README.md), the actual nonzero quadratic pure defect \(\mathbf g=A\mathbf c-\mathbf c^{\odot2}/2\) cannot have five distinct support clocks. This eliminates one of the three support alternatives \(1,2,5\) in the [tight scalar mesh](../dirk14-width-twenty-tight-quadratic-five-ghost-mesh/README.md). The one- and two-clock alternatives are not excluded here.

The proof uses the literal first four physical rows to force the quadratic pure defect, restricted to the ghosts, to be a polynomial dividing its own anchored primitive. Thus that defect is a monomial. The first nonzero exterior row then has two incompatible exact scalar primitives.

## 1. Genuine ghost flags

Use actual \(C=\operatorname{diag}(\mathbf c)\), \(\mathbf g=A\mathbf c-\mathbf c^{\odot2}/2\), true \(E_j,F_j\), grade equal to rooted tree size minus one. The cited reduction supplies the five literal coordinate axes \(K\) with \(b_i=d_i=0\), where \(d\) is the actual reflected quadratic covector, and
\[
                     f_2,f_3,f_4,f_5=1,2,3,4,\qquad F_5\subset K.
\]
The actual \(L_7(\mathbf c)\in F_7\) is provided by the tight original rank ingress. Every pure stage vector through grade five vanishes on the *exterior*, the physical rows outside the five ghost axes.

Suppose \(\mathbf g\) has five distinct support clocks. All five ghost rows therefore have nonzero \(g_i\), and their numerical clocks are distinct. Genuine clock advancement and the rank counts give
\[
        F_3=\mathbf g\mathcal P_1(C),\qquad
        F_4=\mathbf g\mathcal P_2(C),\qquad
        F_5=\mathbf g\mathcal P_3(C).
\]
The actual pure product \(\mathbf g^{\odot2}\in F_4\) implies that on the ghosts
\[
                            g_i=G(c_i)
\]
for one nonzero \(G\in\mathcal P_2\), by cancelling each nonzero \(g_i\). No assertion is made about evaluating this polynomial on exterior rows: there \(g_i=0\) by purity.

## 2. The first four physical rows are distinct ghosts

If the first actual exterior row \(i\) had at most three preceding ghosts, use \(A(\mathbf g\odot\mathbf c^{\odot j})\in F_{3+j}\subset F_5\) for \(j=0,1,2\). These true extensions vanish at \(i\), where the diagonal input \(g_i c_i^j=0\). Thus for every such \(j\),
\[
                            \sum_{\ell<i}a_{i\ell}g_\ell c_\ell^j=0.
\]
The distinct preceding ghost clocks, nonzero \(g_\ell\), and three Vandermonde moments force every preceding tap zero. (If there are no preceding ghosts, this is empty.) The row has only its own diagonal, which equals its row sum \(c_i\). If \(c_i\ne0\), its quadratic defect would be \(c_i^2/2\ne0\), contrary to \(g_i=0\). If \(c_i=0\), the entire row is zero, so all positive-grade rooted stage weights vanish there, agreeing with their scalar profiles at zero; thus every pure \(F_7\) vector vanishes there. That contradicts the actual \(L_7(0)\ne0\) on this row.

Hence the first exterior row has at least four preceding ghosts. As these are preceding the first exterior row, the first four physical rows are literally ghost rows with four distinct clocks.

## 3. The quadratic restricted to the ghosts is a monomial

Write \(G(x)=u+v x+w x^2\). Since the first four physical rows have only preceding ghost inputs (including their own diagonal), for each such row the evaluation of \(A\mathbf g\) equals that of \(A G(\mathbf c)\) exactly. The genuine scalar primitive discrepancies give
\[
           A\mathbf1=\mathbf c,\qquad
           A\mathbf c=\tfrac12\mathbf c^{\odot2}+\mathbf g,\qquad
           A\mathbf c^{\odot2}=\tfrac13\mathbf c^{\odot3}+\mathbf g R(\mathbf c)
\]
for an affine scalar polynomial \(R\), because \(F_3=\mathbf g\mathcal P_1(C)\). Also \(A\mathbf g=\mathbf g T(\mathbf c)\) for an affine polynomial \(T\), by \(AF_2\subset F_3\). Let \(JG(x)=\int_0^xG(t)\,dt\). Consequently the actual equality in each of the first four rows is
\[
               JG(c_i)=G(c_i)\bigl(T(c_i)-v-wR(c_i)\bigr).
\]
The two polynomials have degree at most three; equality at the four distinct real ghost clocks proves the identity on all \(x\). In particular \(G\mid JG\).

A nonzero polynomial in characteristic zero dividing its anchored primitive must be a monomial. To see this over an algebraic closure, every distinct root of \(G\) of multiplicity \(m_j\) must be a root of \(JG\), and its derivative \(G\) then makes its multiplicity in \(JG\) equal to \(m_j+1\). As \(\deg(JG)=\deg(G)+1\), there can be at most one distinct root; if that root is nonzero, the additional primitive root at zero exceeds the degree. Thus all roots, if any, are zero. Here \(\deg G\le2\), so
\[
                            G(x)=\kappa x^m,\qquad
                    \kappa\ne0,\quad m\in\{0,1,2\}.
\]
This concerns the actual five ghost values only.

## 4. The first nonzero exterior row forces incompatible diagonals

The true scalar moment \(\mathbf b^\mathsf T\mathbf c^{\odot2}=1/3\), and the literal zero weights on every ghost, guarantee an exterior physical row with a nonzero clock. Choose the first such actual row \(i\), with \(a=c_i\ne0\). Every preceding exterior row has zero numerical clock.

For each \(j=0,1,2\) the genuine extension \(A(\mathbf g\odot\mathbf c^{\odot j})\) vanishes at this exterior row by the \(F_5\) support. Its diagonal and exterior input entries are zero because the true \(\mathbf g\) is zero on exterior rows. On preceding ghost rows the monomial identity therefore gives
\[
                      \kappa\sum_{\ell<i,\ \ell\in K}a_{i\ell}c_\ell^{m+j}=0.
\]
Choose two distinct positive exponents \(r=m+j\) in this range. They can be \(1,2\) if \(m=0\) or \(1\), and \(2,3\) if \(m=2\). They are at most four. For each such exponent, the true scalar primitive error \(A\mathbf c^{\odot r}-\mathbf c^{\odot(r+1)}/(r+1)\) belongs to \(F_{r+1}\subset F_5\), so is zero at \(i\). All preceding exterior scalar inputs vanish by their zero clock, and the other preceding tap sum vanishes by the displayed true quadratic mark. Thus
\[
                       a_{ii}a^r=\frac{a^{r+1}}{r+1},
                       \qquad a_{ii}=\frac a{r+1}.
\]
The two different positive exponents give different required diagonals since \(a\ne0\), a contradiction.

This excludes the five-distinct support alternative without a numerical pole assumption, without a sign premise on weights, and without changing the original physical chronology.

## Replay and scope

The exact replay checks the polynomial degree and ghost Vandermonde budgets and verifies the two positive scalar exponents for each monomial degree. All rank, support and tight-ingress hypotheses are pinned to the earlier five-ghost reduction and scalar mesh. The argument is a written real proof, not a global width-twenty exclusion or a new Lean-native theorem.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
