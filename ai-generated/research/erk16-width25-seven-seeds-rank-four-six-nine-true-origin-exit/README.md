# The last rank-four six-contrast nine-pool chart is impossible

Consider an original strictly explicit 25-stage tableau of
ordinary order sixteen over a characteristic-zero field
or a field of characteristic \(103\). Assume pure ranks
\(f_7=7,f_8=10\) in rooted grade (tree size minus one),
seven numerical reflected quadratic-seed labels, original
nonorigin blind rank four, six numerical true contrasts,
nine nonzero signed \(yb\)-pools, and the original physical
origin a true contrast. **This chart is impossible.**

The key argument is a single literal grade-twelve
pairing. First the blind weights are forced to vanish.
Then the seven-label Lagrange line makes that pairing a
nonzero scalar. This argument uses every paid field
once the actual partner is nonzero. The currently
applied nonzero-partner theorem is over characteristic
zero or \(103\). No field-ordered positivity, leakage
placement, or separate remaining width-25 stratum is used.

## 1. The actual nonzero partner and the blind weights

Write \(y=1-c,\ C=\operatorname{diag}(c)\),
and \(d=2A^{\mathsf T}(yb)-y^2b\). Use the
[original physical leakage proof](../erk16-width25-seven-seeds-rank-four-six-physical-leak/README.md)
for the actual full \(E_8\) band and its forward structure.
In particular the three noncontrast nonzero \(yb\)-pools
are precisely three seed-only labels where \(Q=0\);
the other four seed labels are active (\(Q\ne0\)).
Let \(M_3\) be the monic hull on those three missing
labels, \(P_4\) the monic hull on the four active seed
labels in the **reflected** variable, and
\(P_7=M_3P_4\).

The earlier
[exact cubic-fit exit](../erk16-width25-seven-seeds-rank-four-six-nine-cubic-fit/README.md)
leaves only literal quartic \(Q\), since \(Q\ne0\)
has three distinct roots. Then the
[six-late-seed result](../erk16-width25-seven-seeds-six-actual-late-seeds/README.md)
earns \(P=\kappa M_3\) with \(\kappa\ne0\) for the actual
fit, up to common scaling. The factor \(M_3\) in \(P\)
also follows directly from the true seed relation:
\(Q=0\) at each missing seed label, and every physical
seed at that label has \(d_i\ne0\).

Use the original \(w\in F_4\) with exact paired trace
\[
              d_iw_i=d_iQ(y_i),\qquad
                 y_i b_i w_i=d_iP(y_i)
\]
on seed rows. In particular at an active seed label
\(\alpha\) the first relation gives \(w_i=Q(\alpha)\)
on both physical seed rows, without merging them.
Here \(P(\alpha)=\kappa M_3(\alpha)\ne0\), and
\(d_i\ne0\), so the second relation forces
\(\alpha\ne0\). The signed \(d\)-pool is zero
at each of the seven seed labels, by the paid
degree-six Lagrange moments. Thus at an active
label the second relation, divided by
\(\alpha Q(\alpha)\), shows that its signed
pool of **physical \(b_i\)** is also zero.

Let \(\mathcal H\) be the original compensated
rank-four nonorigin blind carrier, and \(U\)
its rank-three \(F_5\) kernel. It is
clock-stable, contained in \(F_7\) and vanishes
at the live terminal. Define \(w_{\mathcal H}\)
to have the original blind reads of \(w\) with
terminal compensation. Here is why it is not in
\(U\). The actual single advances give
\(W=F_7+CF_7\), of dimension eight, spanned by
\(U\) and the five classes of \(w,Cw,\ldots,C^4w\).
Let \(L_4\) be the monic polynomial on the four
active **forward** seed clocks. The vector
\(L_4(C)w\) is pure, has zero seed read, and has
zero read on true contrasts and terminal because
\(w\in F_7\) and these are live zero-seed rows.
It is in \(\mathcal H\setminus U\), the latter
by its nonzero highest clock component. Its blind
reads are those of \(L_4(C)w_{\mathcal H}\);
both columns are in \(\mathcal H\), so compensation
makes them equal. If \(w_{\mathcal H}\in U\),
clock stability would make this column belong to
\(U\), a contradiction. Therefore
\(\mathcal H=U+K w_{\mathcal H}\).

On \(\mathcal H\) consider the functional
\(h\mapsto \sum_{\rm blind}b_i h_i\).
It equals \(-b_t h_t\), by compensation,
and therefore kills \(U\). It also kills
\(w_{\mathcal H}\): in the original equation
\(b^Tw=0\), the active seed terms cancel within
their signed \(b\)-pools just proved; the missing
seed rows have \(Q=0\); true contrast rows and
the terminal have zero \(w\)-read. The only
remaining sum is its blind read. The functional
therefore vanishes on \(\mathcal H\). Evaluating
it at each original compensated blind axis proves
that **every physical blind \(b_i\) is zero**.
This argument permits the two-site leakage arm
and unit blind clocks.

## 2. The seven-node trace and the impossible pairing

For an original column \(v\), define
\[
             \Theta_\alpha(v)
                        =\sum_{i:y_i=\alpha} d_i v_i
                    \quad(\alpha\text{ a seed label}).
\]
The exact original annihilator \(E_8^\perp
=dK[Y]_{\le5}(y)\) says that for \(v\in E_8\)
these seven traces annihilate powers \(0,\ldots,5\).
The six-by-seven Vandermonde equations have rank
six. Their kernel is exactly the line
\[
                \Theta_\alpha(v)=\frac{\rho(v)}{P_7'(\alpha)}.
\]
Indeed Lagrange interpolation of \(Y^k\) on the
seven distinct labels and comparison of the
\(Y^6\) coefficient gives this kernel vector
for each \(0\le k\le5\). Its denominators are
nonzero and dimension makes the kernel exact.

The trace is not identically zero on \(E_8\).
Otherwise the seven physical signed fibre rows,
independent because of their nonempty disjoint
supports, would all belong to its six-dimensional
annihilator. The trace is zero on every evaluated
scalar polynomial since every signed \(d\)-pool
vanishes. The genuine scalar/pure decomposition
of \(E_8\) therefore supplies \(v\in F_8\)
with \(\rho(v)\ne0\).

The componentwise product \(v\odot w\) is
a genuine pure column of grade at most \(8+4=12\),
hence \(b^T(v\odot w)=0\) by ordinary order
sixteen. Blind terms are zero from Section 1.
Missing seed, true contrast, and terminal terms
have \(w=0\). At each active label, the actual
relation \(\alpha b_iw_i=d_iP(\alpha)\)
inserted into this very pairing leaves
\[
 \begin{split}
 0=b^T(v\odot w)
   &=\sum_{\alpha\ \rm active}
             \frac{P(\alpha)}{\alpha}\Theta_\alpha(v)\\
   &=\kappa\rho(v)\sum_{\alpha\ \rm active}
                    \frac{M_3(\alpha)}{\alpha P_7'(\alpha)}
     =\kappa\rho(v)\sum_{\alpha\ \rm active}
                    \frac{1}{\alpha P_4'(\alpha)}.
 \end{split}
\]
The last equality uses the actual factorization
\(P_7=M_3P_4\) at a distinct active label.
Finally the four-node Lagrange interpolation
of the constant polynomial \(1\), evaluated
at zero, gives
\[
             \sum_{\alpha\ \rm active}
                          \frac{1}{\alpha P_4'(\alpha)}
                       =-\frac{1}{P_4(0)} .
\]
Here all \(\alpha\ne0\) were earned from the
nonzero actual partner and seed entries, so
\(P_4(0)\ne0\). The sign follows from the
denominator \(0-\alpha\) in each cardinal
factor. The resulting scalar
\(-\kappa\rho(v)/P_4(0)\) is nonzero,
contradicting the paid grade-twelve equation.

This completes the stated last true-origin
nine-pool chart, not the separate many-seed
zero-fifth chart or any lower eighth rank.
