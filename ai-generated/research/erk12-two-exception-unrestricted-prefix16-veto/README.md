# Three arbitrary final rows cannot complete this sixteen-row inlet

Fix only the first sixteen physical rows of the
[two-exception nonunit construction](../erk12-seventeen-two-exception-nonunit-beta),
with its stated parameters. **No real strict nineteen-stage order-twelve
tableau has this prefix**, regardless of the next three rows and of
all nineteen output weights. In particular the old rough sites are
allowed to carry weight. The result replaces the earlier
[active-support-only obstruction](../erk12-seventeen-two-exception-second-beta-ten)
on this prefix. It is not a lower bound for other nineteen-stage
tableaux.

Use the normalized actual rooted profiles \(F_t\) and primitive
\(U_t=|t|AF_t\) from the construction, and set
\[
 \ell_m(f)\coloneqq \int_0^1\frac{(1-X)^m}{m!} f(X)\,dX .
\]
A row true for \(\ell_m\) through size \(k\) means that its value on
each actual \(F_t\) of size at most \(k\) is \(\ell_m(X^{|t|-1})\).
If the completed tableau had order twelve, the row
\(\mathbf b^\top A^m\) would be true for \(\ell_m\) through size
\(12-m\), by extending each original tree \(m\) times. For a strict
nineteen-stage method its support lies among the first \(19-m\)
physical rows.

## 1. Low rooted marks restrict which old weights can be nonzero

Take the three-vertex chain \(t=[[\bullet]]\) and its actual
primitive discrepancy
\[
 \mathbf D\coloneqq U_t-\mathbf c^{\odot3}
                  =6A^2\mathbf c-\mathbf c^{\odot3}.
\]
For a row \(\mathbf q^\top\) true through size \(k\), the original
roots with one size-three child and \(j\) leaves give
\(\mathbf q^\top C^j\mathbf D=0\) for \(0\le j\le k-4\).
The roots with two copies of that child give
\(\mathbf q^\top C^j\mathbf D^{\odot2}=0\) for \(0\le j\le k-7\):
expand the square and use, respectively, a root with two such
children, one child and \(j+3\) leaves, or \(j+6\) leaves. Each
term has the same continuous moment. No sign assumption on
\(\mathbf q\) is needed.

Only old physical stages 2 through 6 have nonzero \(D_i\). Their
clocks and discrepancies, obtained directly from the unchanged
first six rows, are
\[
\begin{array}{c|ccccc}
 i&2&3&4&5&6\\ \hline
 c_i&2h/3&h&2h&2h&hw\\
 D_i/h^3&-8/27&-1&4&-8&w^2(w-2).
\end{array}
\]
Here \(hw=1/3\), and the certified seed separates the four groups
\(2h/3,h,2h,hw\) from one another and from 1. The old active
support (stage 1 and stages 7 through 16) has \(D_i=0\) by the
pointwise low profiles of the construction. Equivalently, for
each of its strict adjoint-appended rows, the actual lower unary
read fixes the new primitive \(U_t=c_i^3\) using the old honest
sites and the nonzero new mass.

For \(k=10\) allow one new physical site; for \(k=11\) allow two.
The linear marked moments separate every group sum of \(q_iD_i\)
by Vandermonde, since there are at most five or six groups,
respectively. A new label outside the four old groups that
appears only once has zero squared mass as well. Thus the squared
moments need separate only the four old groups when \(k=10\),
and at most five groups when \(k=11\) (the fifth can be a new
double label). The displayed powers suffice, so each of these
squared group masses vanishes. At any old rough label not shared
by a new row, this gives zero weight on its rough singleton or
on both its rough twins. For the twins the two by two determinant
is \(D_4D_5(D_5-D_4)\ne0\). Any old honest rows at the same clock
contribute zero to both marks. Therefore **only rough sites at
the appended clocks can carry weight**, for either of these
two rows.

## 2. A missing moment target on the old active support

Use a fixed size-five child \(s=[\bullet,\bullet,\bullet,\bullet]\)
and define \(\mathbf H\coloneqq(U_s-\mathbf c^{\odot5})/\varepsilon_s\),
where \(\varepsilon_s\ne0\) is the original size-five source
amplitude. This is the published \(H_i\) at every old active site;
at any appended row it just denotes its actual, possibly different
discrepancy divided by the same constant.

Use the eleven moments \(1,c,\ldots,c^7,H,cH,c^2H\).
Write \(\mathcal M_m\) for the corresponding continuous target
(the scalar \(\ell_m\) moments and three zeros). The actual ten
active coordinate rows through physical stage fifteen, augmented
by \(\mathcal M_2\), have nonzero determinant. A direct outward
evaluation of that specific eleven by eleven matrix gives
\(-6.20247666572726\ldots\,10^{-23}\). Thus \(\mathcal M_2\)
is not in the active width-fifteen image. The actual second-Beta
deficit also has the elimination proof in the
[previous packet](../erk12-seventeen-two-exception-second-beta-ten).

The targets \(\mathcal M_3,\mathcal M_4\) are both in that image,
via the two original-tree rows through eight. If \(q_3\) is the
true third-Beta weight through nine on width sixteen and
\(y=c_{15}\), then \(q_3(C-yI)\) has moment target
\((1-y)\mathcal M_3-4\mathcal M_4\), by adding one leaf at the
root. Its sixteenth coefficient is nonzero. Thus the sixteenth
coordinate row lies in the width-fifteen image, and
\(\mathcal M_2\) is still absent on old active width sixteen.

## 3. Apply the two adjoints without support assumptions

Write \(a=c_{17}\), \(d=c_{18}\), and let
\(q_2=\mathbf b^\top A^2\), \(q_1=\mathbf b^\top A\) for a
hypothetical completion. The full row \(q_2\) is true through
ten and \(q_1\) through eleven.

* Multiply \(q_2\) by \(C-aI\). This kills the new stage 17
  and, by §1, every possibly nonzero old rough entry of \(q_2\).
  On the eleven moments it realizes
  \((1-a)\mathcal M_2-3\mathcal M_3\) on the old active support.
  The missing target forces \(a=1\).
* Multiply \(q_1\) by \((I-C)(C-dI)\). This kills both new
  stages within its support, and all its possibly nonzero old
  rough entries. It realizes \(2(1-d)\mathcal M_2-6\mathcal M_3\)
  on the same support, so \(d=1\).
* Now \(q_1(I-C)\) realizes \(2\mathcal M_2\) there, a
  contradiction.

For each multiplication these target identities follow from
\(\ell_m((1-X)f)=(m+1)\ell_{m+1}(f)\). All uses of the moments
are literal rooted conditions: the marked ones are obtained
by comparing a root with one size-five child and \(j\) leaves
to the all-leaf root. Through \(q_2\) the largest required marked
size is nine, and through \(q_1\) it is ten, within their respective
budgets. The new rows need not satisfy any pointwise simplifying
assumption.

## Replay

Set RK_RESEARCH_DIR to the published research directory. Python 3
and python-flint suffice. The replay pins the exact algebraic
prefix, checks the rough stage formulas over the rational
polynomial ring, checks the actual original marked child and
augmented moment determinant at the real seed, enumerates all
new clock incidence patterns of §1, and checks the shift identities
over rational numbers. The algebraic argument above establishes
the scope of the exclusion; this is not a Lean theorem.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
