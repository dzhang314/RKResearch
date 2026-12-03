# Two literal real twenty-stage DIRK methods of exact order ten

Assemble the
[actual fourteen-old degree-nine bank](../dirk14-fourteen-old-degree-nine-seven-measured/README.md)
and all six raw reverse rows of the
[guarded scalar and restore fixture](../dirk14-degree-nine-six-new-raw-and-restores/README.md).
For each old embedding this gives one genuinely lower
triangular real twenty-stage tableau of **exact ordinary
order ten**, with thirteen live individual weights.
All 1,205 original rooted order conditions through ten
are independently replayed. A specified size-eleven
tree fails strictly on the same tableau. This is a
baseline for the new order-fourteen construction
lane, not a narrower DIRK10 or DIRK14 stage bound.

## Literal forward assembly

In the physical forward order, take the fourteen old rows
unaltered, followed by the six verified new rows in reverse
of their \(M\) chronology. Take the real new lower block
\(N\) to be the reversed-coordinate transpose of the
actual signed \(M\), and reverse the new scalar restore
vectors the same way. For each original coordinate vector
\(e_j\) on the old block, let \(p_j=D(e_j)\). The literal
new-to-old column entries in physical new row \(i\) are
\[
  J_c p_j(c_i) -\sum_{l\le i}N_{il}p_j(c_l)
                   +\sum_{k=6}^9(k_k)_i[c^k]p_j.
\]
This binds the actual fold on every scalar or nonscalar
input, not only the roots used in its construction.
The specified clock is the true row sum by the same
formula with constant input. The old weights are zero
off the seven measured old coordinates; all six true
new weights are nonzero. The reversed signed columns
are literal and no relation requires a positive matrix.

## Why every rooted condition through ten holds

All profiles through seven are individually pure on
every weighted coordinate: this was proved for the
measured old rows and follows by rooted induction for
the new fold. In particular the factors from any root
child of size at most six take the true scalar powers
on the entire weighted support. In a tree of size at
most ten there is at most one root child of size
\(n\ge7\); all its siblings have total size
\(j\le9-n\). For such a profile it suffices to transfer
the weighted \(c^j A v\) integral, after expanding
\(c=1-X\), from the unary side to the leaf-padded
side. The comparison at \(X^r\), \(r\le j\), is the
literal polynomial integration-by-parts formula
for the fold, with residual \(D_r^\top Z(v)\).
The scalar term has degree at most twelve here and
integrates to zero, while every needed \(m_{k,r}\)
vanishes by the verified original scalar restores.

If \(r=0,1\) the residual is zero because the actual
\(D_0,D_1\) are zero. For \(r=2\), only \(n=7\)
can occur within this order-ten budget. The actual
\(F_7=F_6+\mathbb R d\) and true new purity through
seven show that \(Z_7\) is spanned by the old
\(D(d)\) evaluated on the new rows, already in
\(B_7P_2\). The actual \(D_2\) annihilates this
space by its verified cofactor form. Thus all those
original integration-by-parts comparisons hold.

Now induct on the size of the largest root child,
simultaneously on all trees through ten. A tree with
only small root children is paid by scalar quadrature.
For the single larger child case the preceding
comparison expresses its unary test as weighted
\(X^{r+1}v/(r+1)\): each term after expanding \(X\)
is a scalar multiple of that child's root with
additional leaves. Its largest child is strictly
smaller than the original large root child, so it
is paid by the induction. Continuous polynomial
integration by parts gives the same value for the
exact elementary weight, which concludes the
ordinary order-ten implication independently of
interval tests.

## Strict size-eleven failure and the original next gate

Write \(\rho_6=Ac^6-c^7/7\), a genuine rooted
size-eight combination, and \(\Gamma_6=Z(\rho_6)\).
Consider the tree whose three root children are two
leaves and one unary extension of a six-leaf corolla.
Its tree factor is \(616\). Its literal elementary
weight is \(b^\top c^2 A^2 c^6\). The actual scalar
restores pay \(b^\top c^2 A c^7/7=1/616\) and all
\(b^\top X^j\rho_6=0\) needed up to \(j=3\).
Consequently the literal defect at this tree is
\[
               b^\top c^2 A\rho_6 =D_2^\top\Gamma_6.
\]
Here the terms with \(D_0,D_1\) vanish, and the
coefficient of \(X^2\) in \(c^2\) is one.
Both actual defect values are in
\((-5.18,-5.15)\,10^{-7}\). This is the precise
not-yet-paid next gate, not a general obstruction
for other scalar inputs.

A useful equivalent form follows without arbitrary
adjustment of \(k_6\). Let \(P=P_6\), \(B=B_7\),
\(R=R_6\) and write \(I_i=\int BP/(X-X_i)\),
\(J_i=\int RP/(X-X_i)\) at a new label. Since the
true \(k_6\) restoration moments through degree six
are paid, the weighted differences
\(w_i(k_6(X_i)-R(X_i))=-J_i/P'(X_i)\)
are the unique six cardinal weights of the negative
density \(R\) on the new labels. Moreover
\(D(A_oc_o^6)-J_c c^6\) agrees with \(R\) at every
measured original old row, so their polynomial
difference belongs to \(B_7P_2\), killed by \(D_2\).
Substitute the actual
\(w_i=I_i/(B(X_i)P'(X_i))\) and \(D_2=\alpha XG\)
to obtain
\[
             D_2^\top\Gamma_6
                =-\alpha\sum_i \frac{X_iJ_i}{I_iP'(X_i)}.
\]
Every denominator is guarded by the same live literal
scalar rule. This form identifies a genuinely separate
constraint for moving data; in this frozen fixture it
is independently replayed against the original tree.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
