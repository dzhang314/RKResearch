# A new-only fifth print is removable through order fourteen

This is a scoped proof for a literal twelve-old/eight-new
degree-seven DIRK fold, not a lower bound on its width.
The old twelve rows are assumed to have the actual low
profile spaces of the
[half-trapezoid paired-sixth bank](../dirk14-degree-seven-half-trapezoid-paired-sixth-print-old/README.md):
the measured old rows are pure through seven, $F_6$
is killed by the scalar decoder $D$ reproducing $P_7$,
and the additional size-seven discrepancy class is
the true $\mathbf d=c^3(Ac^2-c^3/3)$. On measured old
rows, the fifth print is zero. The actual new block
may additionally use a fifth print $\mathbf e$:
\[
 EJD(v_o)+N(v_n-ED(v_o))
  +\mathbf e[c^5]D(v_o)+\mathbf k_6[c^6]D(v_o)
  +\mathbf k_7[c^7]D(v_o).
\]
Here $A$ is the complete physical lower triangular
tableau and the new vector $\mathbf e$ is extended
by zero on old coordinates. All new numerical clock
multiplicities and arbitrary signed weights, including
zero-pool groups, are permitted.

If this tableau has ordinary order fourteen, then
setting $\mathbf e=0$ **without changing any other
literal row parameters** preserves ordinary order
fourteen. In particular a fifth print supported only
in the eight terminal stages does not add a genuine
degree of freedom for this order. The proof does not
delete a physical stage or identify its profiles at
equal clock values.

## Actual zero-model vectors and the terminal orbit

Call a vector a zero-model vector at size $m$ when it
is a linear combination of actual stage profiles of
sizes at most $m$ for which the corresponding linear
combination of continuous pure stage polynomials is
zero. The following statements use physical stage
vectors and their literal tree grades:

- Multiplication by $X=1-c$ increases the size bound
  by at most one by the genuine leaf pad.
- Applying $A$ increases the size bound by at most
  one by a genuine unary tree.
- A componentwise product of vectors at sizes $m,n$,
  with at least one zero-model factor, is a zero-model
  vector at size at most $m+n-1$. Concatenation of the
  two root forests gives the product and its model.
- In a method of order fourteen, a zero-model vector
  at size $m$ is annihilated by $b^\mathsf T X^j$
  for every $0\le j\le14-m$.

The actual new profiles are pure through six from
the old decoder, since their child inputs through
five have scalar degree at most four and all three
prints are then zero. The actual old piece of
$Ac^5-c^6/6$ is in $F_7$ and is a combination of $F_6$
and $\mathbf d$. Each $F_6$ deviation extends with zero
on the new coordinates by their purity through six.
The literal $\mathbf d$ also extends by zero there
since $Ac^2=c^3/3$ on new rows. Subtract these genuine
old deviations from $Ac^5-c^6/6$. The remaining
full vector is exactly the extended $\mathbf e$.
Hence $\mathbf e$ is a true zero-model vector at
size seven, not an arbitrary choice of numerical data.

Let $U$ be the eight-dimensional terminal coordinate
space; $X,A$ preserve it by chronology. On this space
let $\Pi$ take the **weighted** sum at each distinct
new numerical label having at least one live weight.
If there are $g$ such labels, then $\Pi$ has rank $g$
from its disjoint, nonzero rows. Put $d=8-g$ and
$V=\ker\Pi$, of dimension $d$. If $g=0$ the claim
is immediate, since all new outputs are unweighted
and the old rows do not read them.

For each $i$, let $L_i$ span the literal words in $X,A$
of length at most $i$ applied to $\mathbf e$.
They are supported on $U$ and are zero-model at
size at most $7+i$. If $i\le d$, the true output
moments include all powers through
$14-(7+d)=g-1$. Vandermonde interpolation on the $g$
distinct numerical labels gives $L_i\subset V$:
these are full weighted pools, not signs or a scalar
averaging heuristic. If $\mathbf e\ne0$, strict
growth from dimension one through all $d$ steps
is impossible. Thus $L_i=L_{i+1}$ at some step below
$d$, and that span $L$ is jointly invariant under
$X,A$. The case $d=0$ already forces $\mathbf e=0$.
In all cases there is an invariant annihilator
$L\subset V$ containing $\mathbf e$. In particular
$b^\mathsf T L=0$ and any polynomial in $c$ preserves $L$.

## Original rooted outputs after removing the print

Let $A'=A-\mathbf e[c^5]D$ in the new block. This
does not change row sums, since the decoder's
coefficient of $c^5$ on constants is zero, and
modifies only existing earlier old columns. It
preserves the lower triangular chronology. Its
action agrees with $A$ on $U$, so it preserves $L$.
The old bank is unchanged, and all profiles
through six are the same for $A,A'$. In the
modified tableau, the factor $A'\varphi_{A'}(T)$
for a child of size at most six is a pure
polynomial in $c$ on the whole terminal bank.

For each tree compare the actual stage profiles
for $A$ and $A'$. A changed root factor first has
a child of size six. For a size-six child the
change is precisely a scalar times $\mathbf e$,
because the child's input is still unchanged.
More generally a factor change is in $L$ if its
child's profile difference was in $L$: it is
$A$ applied to that difference plus a scalar
multiple of $\mathbf e$ from the removed print.

Through size twelve there is at most one changed
factor and all other siblings then have size at
most five. The unchanged factors are pure
polynomials on $U$, so the stage difference is
in $L$. At size thirteen the only extra case
has two size-six children, giving difference
in $L+\mathbb R\mathbf e^2$. The original
$\mathbf e^2$ is zero-model at size thirteen.
Consequently the weighted outputs already agree
through thirteen.

At size fourteen the only extra cases are the
following.

1. Two size-six children and a leaf can give
   a term proportional to $c\mathbf e^2$.
   It is an original zero-model profile at size
   at most fourteen, hence its weighted output
   is zero.
2. A size-six child and a size-seven child can
   give the term $\mathbf e\,A\varphi_A(T_7)$
   times a scalar. To see that this is the only
   potentially non-$L$ term, telescope the size-six
   factor first, keeping the original size-seven
   factor; the other difference is multiplied by
   the modified pure size-six factor. The displayed
   product is itself original zero-model of size
   at most $7+8-1=14$, so pays the missing weighted
   read without requiring equality of the raw
   size-seven stage factors.
3. A unary size-thirteen child can carry the
   previous $\mathbf e^2$ term. Its only new
   output is a scalar times $A\mathbf e^2$,
   an original zero-model vector at size
   at most fourteen, hence weighted zero.

All remaining cases use a difference in $L$
times a pure polynomial on $U$. This proves
that the original rooted weights are identical
through fourteen. The argument never assumes
$L$ is closed under componentwise multiplication.
In particular it retains the relevant square
and mixed-product tests at their genuine grades.

This removal does not cover a measured **old**
fifth print or a larger terminal block at the
same grade budget. In the old-print case the
zero-model vector need not be supported in the
eight terminal coordinates, so the pooling
dimension argument does not apply.

## Replay

The written proof handles the actual linear
algebra and tree updates. The Python replay
independently checks the size and product census.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
