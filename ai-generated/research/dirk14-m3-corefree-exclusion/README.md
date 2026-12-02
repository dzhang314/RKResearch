# Real DIRK14 width nineteen: the original full \(M_3\) core-free reverse cell is impossible

**Result.** No real ordinary lower-triangular width-19 order-14
RK tableau with the original full-\(E_{11}\) \(M_3\) double gain
can have zero maximal clock-invariant core in the true reflected
\(M_6\). The \(M_3\) double gain means
\((e_7,\ldots,e_{11})=(14,15,16,17,19)\).
The original-rank theorems supply \(C(2)\), \(c_s=1,\ Ae_s=0\),
\(b_s\ne0,\ e_s\in E_7,\ e_6=12,\ (f_6,f_7)=(5,6)\).
This is one original rank cell, not exclusion of every \(M_3\)
or an improved unrestricted stage count.

Use the original
[rank](../dirk14-width-nineteen-original-rank-ingress/README.md),
[marked full-\(E_{11}\)](../dirk14-width-nineteen-full-eleven-forces-marked-c2/README.md)
and
[non-full exclusion](../dirk14-width-nineteen-nonfull-closure/README.md).
Let grades be tree size minus one. The actual first forward
row is zero. All \(F_6\) vanish also at the true terminal
by the paid \(6+7=13\) pairing with the literal \(e_s\).
Outgoing and incoming Hermite give \(F_6,F_7\) neither
invariant, and \(F_7=F_6+CF_6\). In reverse chronology
\(N=A^{\mathsf T}\) reversed, \(Y=1-C\) reversed, \(v=b\)
reversed; \(D_1=D_2=0\), the first row and clock are zero.
Put \(M_j^0=\operatorname{Ann}E_{13-j}\cap\{m_s=0\}\).
These are ranks \(2,3,4,5,6\) at \(j=3,4,5,6,7\):
\(e_s\in E_7\), and \(e_s\notin E_6\) by the fixed
\(x(1-x)\) Gram applied to a hypothetical degree-six
profile of that vector (with zero value at zero).
The reflected \(M_6,M_7^0\) noninvariance and
one-clock-exit proof in the
[marked one-escape audit](../dirk14-m4-cubic-hiding/README.md),
§1 before its \(M_4\) saturation, uses only the dimensions
\(5,6\) and the genuine marked primitive moves. Thus
for the present **zero invariant reverse core**,
\[
       M_j^0=qP_{j-2}(c),\quad 3\le j\le7,
                         \qquad r_q\ge7 .
\]
For \(j=3,4,5\) compare the last two consecutive
\(Y\)-caps backwards, then use these exact ranks.
The generator \(q\) kills \(E_{10}\); in particular
its scalar moments through degree ten are zero.
There is no assertion \(q=D_3\).

## 1. The true forward low chart and the clean cardinal cap

Let \(U\) be the largest forward \(C\)-invariant subspace
of \(F_6\), \(z=\dim U\), \(r=5-z\). The real symmetric
one-escape bands give
\[
 F_6=U\oplus wP_{r-1}(c),\quad F_7=U\oplus wP_r(c),
 \quad Z_8=F_7+CF_7=U\oplus wP_{r+1}(c).
\]
The outgoing three-detector cap gives \(z\le3\).
Every one of these vectors vanishes at both literal
endpoints. The canonical terminal polynomial is
\[
  e_s=G(c)+u_s+wS_s(c),\quad G=xD,\quad
  D=L_7'/56,\quad \deg S_s\le r,\quad u_s\in U .
\]
Here \(L_j\) denotes the shifted Legendre polynomial
with \(L_j(1)=1\). This follows from the true
\(e_s\in E_7\) and the \(b(1-c)P_5\) tests: its scalar
profile is zero at zero, one at one, and its quotient
by \(x\) is the normalized degree-six Jacobi polynomial
for \(x(1-x)\). In particular \((C-I)G(c)\) is a
genuine vector of \(Z_8\) by \((C-I)e_s=0\).

The direct \(E_8=P_7(c)\oplus Z_8\) has all fifteen
ranks: \(Z_8\) is seven-dimensional, and any scalar
overlap has two endpoint zeros and \(P_5\) tests
at \(8+5=13\), hence zero by the \(x(1-x)\) Gram.
Since \(Z_8\subset F_8\), the scalar part of any
genuine \(F_8\) vector in this direct decomposition
is on the line \(H_8=L_7+L_6\) by the same \(P_5\)
tests and the true zero origin. \(H_8(1)=2\) and
\(H_8(a)=2a L_7(a)\ne0\) at each proper root \(a\)
of \(D\), by the shifted Legendre derivative identity.

Call a row clean here when \(q_i=0,b_i\ne0\).
The true \(bF_6\subset qP_4\) makes all \(F_6,F_7\)
zero there; the terminal relation puts its clock
on the eight fixed Lobatto sites
\(\Lambda=\{0,1\}\cup D^{-1}(0)\). Also
\(\operatorname{Ann}M_7^0=E_6+\mathbb R e_s\);
thus each such \(e_i\in E_7\). There is at most one
clean row per clock, since its scalar profile reads
its literal indicator on all clean rows. At clock
zero only the actual first row can be clean, by
the zero origin of \(F_7\); at clock one only the
terminal can be clean by the terminal relation.

Let \(\beta_t=\int_0^1\ell_t(x)\,dx\), where
\(\ell_t\) is the degree-seven Lobatto cardinal
at \(t\in\Lambda\). This exact rule integrates
degree thirteen by division by the eight-root
hull and the Jacobi moment test. Every \(\beta_t\)
is positive: for proper \(t\) isolate it with
\(x(1-x)(D/(x-t))^2\); for the endpoints use
\((1-x)D^2,xD^2\). All these degrees are paid.
At a proper clean row \(i\) its degree-seven
profile is \((b_i/\beta_{c_i})\ell_{c_i}\):
test every \(P_6\) and use the matching zero
origin to separate the profiles by the \(x\)-Gram.

Suppose there were three proper clean rows with
earlier clocks \(a,b\) and later clock \(t\).
At the earlier two actual coordinates \(Ae_t=0\)
by chronology. Its degree-eight primitive is
\((b_t/\beta_t)J\ell_t\) and its true \(F_8\)
error at clean rows is a single scalar multiple
of \(H_8\), since \(Z_8\) vanishes at them.
Therefore
\[
                    J\ell_t(a)H_8(b)-J\ell_t(b)H_8(a)=0 .
\]
The [independent Lobatto cardinal check](../dirk14-m5-corefree-cubic-hiding/README.md)
and the new replay below exclude all 120 ordered
triples of distinct proper roots. Thus there are
at most **two proper clean rows**. No sign of a
raw \(b_i\) was assumed.

## 2. The actual cubic is jointly hidden in this \(M_3\) cell

Let \(h=Ac^2-c^3/3\ne0\) be the genuine forward cubic
(the first nonzero forward clock cannot satisfy both
the quadratic and cubic diagonal tests). The actual
reflected identities are
\[
                   qh=qP_4(Y),\qquad bh=qL_1(Y)
\]
with degrees at most four and one. Indeed \(q\) is
grade three and kills \(h E_7\subset E_{10}\);
the ordinary grade-three product is in \(M_3\).
Thus \(\theta=bP_4(Y)-qL_1(Y)\) is supported only
at actual clean rows. For every scalar \(Q\in P_7\),
\(\sum\theta_i Q(y_i)=\int P_4 Q\), because
\(4+7\le13\) and \(1+7\le10\).
Comparing with the fixed positive Lobatto rule
and testing its seven-degree cardinals identifies
the pools of \(\theta\) at all eight labels with
\(\beta_a P_4(a)\).

If \(P_4\ne0\), the at most four physical clean rows
leave at least four fixed zeros of \(P_4\). Thus
exactly four rows are used, requiring both endpoints
and exactly two proper ones, and \(P_4\) is the
quartic factor made of the other four proper roots
of \(D(y)\), since \(D\) is invariant by reflection.
Now \(Y\theta\) first becomes nonzero at an interior
omitted root \(a\): its \(y=0\) terminal entry is
removed and the actual \(y=1\) origin row comes last.
Its genuine grade-five commutator \(YN-NY-N^2\)
lies in \(M_7^0=qP_5\) and is zero at the clean
pivot. There it equals \(-N_{ii}^2(Y\theta)_i\).
The zero diagonal and zero earlier input make the
true \(M_6\) primitive read give \(J[yP_4](a)=0\).
The exact fixed replay on the 30 possible omitted
interior pivot/quartic pairs excludes this. So
\(qh=bh=0\) pointwise.

In particular the nonzero true coordinate ideal
\[
                K=\{u:u_1=0,\ b\odot u=q\odot u=0\}
\]
contains \(h\) and lies in \(F_6\). Indeed
\(K\subset\operatorname{Ann}M_7^0=E_6+\mathbb R e_s\),
and writing \(H(c)+f+\eta e_s\), the true origin
gives \(H(0)=0\). The \(b(1-c)P_5\) tests paid at
grade six kill \(H\) by the \(x(1-x)\) Gram; the
\(b\) constant test forces \(\eta=0\) since \(b_s\ne0\).
Thus \(K\subset U\), in particular \(z\ge1\).

## 3. Exact scope of the previously paid forward proof

The forward §§2–5,7 of the
[paid width-18 proof](../../lower-bounds/paid-beta/DIRK-PAID-ORDER-FOURTEEN.md)
apply to this newly obtained \(h\in K\) and the
actual low \(E\)-bands, **with a different fullness
grade for joint blocks**. Here is the binding.

In our actual \(E_8,E_9,E_{10}\) the annihilators
are \(q P_3,qP_2,qP_1\). None is invariant, since
\(r_q\ge7\), and successive ordinary increments
through \(E_{10}\) are unit. Along with
\(CP_7(c)\subset E_8\) from the literal terminal
relation, this gives the exact direct bands
\[
 E_j=P_7(c)\oplus U\oplus wP_{r+j-7}(c)
                              \quad(j=8,9,10).
\]
All their head/core terms are genuine \(F_j\):
start at \(Z_8\) and multiply by \(C\).
Define \(B_{11}=E_{10}+CE_{10}\),
\(B_{12}=B_{11}+C B_{11}\), numerical clock closures.
Their annihilators are \(qP_0,0\), by intersecting
inverse shifts of the \(qP_1\) cap on at least seven
labels; their direct head bands extend the displayed
one to \(j=11,12\), with head/core terms again
genuine \(F_j\) of the clock closure. There are
at least \(r+6\) effective head clocks. We do not
identify \(E_{11}\) with \(B_{11}\); the former is
full, the latter is rank eighteen.

* The necessary \(E_8,F_8\) one-leak \(H_8\) rule
  was proved in §1. The actual \(F_{10}\) two-Jacobi
  scalar leakage rule for terminal-zero inputs is
  unchanged: write the scalar profile in \(P_7\),
  factor its two endpoint zeros, and use the
  true tests through \(P_3\). Comparison under \(C\)
  takes place inside direct \(B_{11}\), reducing
  \(P_8\) modulo \((x-1)G\) via the actual terminal
  relation; no additional direction of \(E_{11}\)
  is used. Consecutive cheap shifts kill the two
  scalar Jacobi coefficients exactly as in §2
  of the paid source.
* The products fitting a grade-four escape use
  only those genuine grades through ten,
  the actual one-head strip, and the exact
  terminal identity. The polynomial comparison
  \(G R+P S_s=0\) then holds on at least \(r+6\)
  effective head labels, even stronger than the
  source needs. The possible scalar factors and
  their degree bounds are unchanged.
* For the descriptions of entire joint blocks,
  substitute the genuine full numerical \(B_{12}\)
  for full \(E_{11}\) of width eighteen: restricting
  to a joint block uses only the unit, \(w\), and
  local \(U\), regardless of the final cap on
  head powers. Thus each clean mismatch block
  still has its exact one-dimensional constant
  quotient and the true zero-at-first-row
  prefix compensation. No grade is assigned to
  a physical coefficient merely because \(B_{12}\)
  is full. The actual diagonal refunds and
  low primitives use the same \(F_6,F_7,F_8\)
  grades, including the same terminal subtraction
  in the affine nondividing case.
* The \(F_4\subset U\), ranks \(f_5=3,4\) alternatives
  use the same true \(F_{10}\) cheap products,
  physical masks and primitive moves through seven.
  The old six-root two-norm proof and its
  [independent real recheck](../dirk14-width-nineteen-nonfull-terminal-one-exclusion/README.md)
  are unchanged.

This is the same grade-sensitive forward transfer
as in the terminal-one non-full proof, §4, except
that the high clock comparison there used actual
\(E_{11},E_{12}\); here the **specified numerical**
\(B_{11},B_{12}\) contain all the needed clock
products, and only these are used.
It leaves just the expensive forward quartic:
\(z=2,r=3,\ v_4=u_4+\kappa w\in F_4\setminus U,\ \kappa\ne0\),
\(P\) a quartic factor of \(D\) with \(P(0)\ne0\).
The representative on joint blocks has
\(v_4\odot w=P(c)w\) literally as in the source.
The reverse §6 degree bounds from width eighteen
are **not** imported.

## 4. Repay the expensive quartic with the true degree-five reverse fit

First \(bU=0\) pointwise, by localization of
\(bU\subset M_6^0=q P_4\) and the at least six
other supported \(q\)-labels. The true signed
profiles in this \(M_3\) chart are
\[
       b v_4=q L(Y),\quad q v_4=q Q(Y),
                \qquad \deg L\le2,\quad\deg Q\le5 .
\]
The second follows because \(q\) kills \(F_4E_6
\subset E_{10}\). It costs degree seven in the
signed flag, not six.

At \(z=2\) there are at least nine raw \(q\) labels.
If any pool is nonzero, at least twelve are
required by its scalar moments through ten.
If all pools are zero, the local \(qw\) pool
at every \(q\)-active label is nonzero:
otherwise its local \(q\)-row would annihilate
\(1,w,U\), hence the full local trace from
\(B_{12}\). All its \(qw\) pooled moments
through degree seven vanish because
\(qP_5\subset M_7^0\) kills the actual \(wP_2\subset F_6\).
Vandermonde on the nonzero local \(qw\) pools
requires at least nine labels in this alternative.

If \(L\ne0\), at least seven distinct \(q\)-labels
have \(L\ne0\). At such an actual \(q\)-active
row \(b_iv_{4,i}\ne0\). Since \(bU=0\) and
\(v_4=u_4+\kappa w\), its \(w_i\ne0\), so
\(Q(1-c_i)=v_{4,i}=P(c_i)\).
Hence \(Q(Y)=P(1-Y)\) by the genuine degree-five
comparison. No scalar weight sign is used.

If \(L=0\), at every actual \(b\)-active row
\(v_4=w=0\) by the same equation and \(bU=0\).
The terminal identity puts ordinary weight only
on the eight Lobatto clocks, each with exact
nonzero pooled weight by polynomial interpolation
and degree thirteen. \(Q\ne0\), as otherwise
\(v_4\in K\subset U\). In the full \(B_{12}\)
joint blocks of \((c,v_4)\), a head block has
\(v_4=P(c)\ne0\) (if this value were zero,
\(\kappa\ne0\) would make its head class zero),
so the local unit and head are proportional
modulo \(U\). A nonhead block with \(v_4\ne0\)
would instead be wholly in \(U\). A genuine
nonhead class has \(v_4=w=0\), so the terminal
identity puts each such scalar slot at a
Lobatto clock. Every ordinary nonzero pooled
site supplies one such slot since \(bU=0\).
There are exactly eight scalar slots, hence
\(19-2-8=9\) head slots, on distinct clocks.
Both can occur at a clock only where \(P(c)\ne0\),
at at most four of the eight Lobatto labels.

A \(q\)-active row in a block wholly in \(U\)
is impossible, since \(q\) kills each local
physical indicator there. Any \(q\)-active
label without a \(q\)-active head slot is a
root of \(Q(1-c)\) (\(v_4=0\) at its only
possible remaining slot). If \(r_q\le11\),
all \(q\) pools are zero by the true eleven
moments. Each of its at least nine labels
then has at least two actual \(q\)-active
physical rows. At most four labels have two
quotient slots, so at least five dimensions
of the local \(U\) are needed at the other
labels. This contradicts \(\dim U=2\).
Therefore \(r_q\ge12\), giving at least
\(12-\deg Q\ge7\) distinct \(q\)-active
head labels. There \(Q(1-c)=P(c)\);
again \(Q(Y)=P(1-Y)\).

In both cases the now genuine grade-four
contrast \(\theta=bQ(Y)-qL(Y)\) is supported
only at clean rows on \(\Lambda\).
Comparing moments through degree seven
(the signed bound is \(2+7\le10\))
gives its exact Lobatto pools \(\beta_aQ(a)\).
Since \(Q\) is the same quartic factor of
\(D\) under reflection, the two omitted
proper \(D\)-roots give active rows.
The reflected \(y=0\) endpoint is killed by
\(Y\), and the \(y=1\) clean endpoint can only
be the literal first forward row, last reverse,
as in §1. Thus its first proper \(Y\theta\)
pivot refunds from \(M_7^0=qP_5\) and
gives \(J[yQ](a)=0\) through \(M_6\).
This is exactly the fixed 30-assignment
nonzero primitive test already used for
\(h\). Contradiction also in the last case.

The core-free \(M_3\) cell is completely excluded.
Neither of its nonzero reverse-core cases is treated.

## Exact and Lean checks

~~~sh
python3 -B verify_inputs.py --repo /path/to/RKResearch
python3 -B replay.py
lean -j1 M3Corefree.lean
sha256sum -c SHA256SUMS
~~~

The replay checks the split factorization of \(D\),
all 120 fixed clean-cardinal determinants, all 30
fixed omitted-interior quartic primitive values,
and the signed degree and actual slot counts.
The whole products are symmetric in the fixed algebraic
proper roots and checked in good split characteristic.
Only fixed polynomial coefficients and root sets are
reduced, not an arbitrary real tableau parameter.
The four stock module checks verify the finite leaves.
The ranked tableau intermediates, actual causality,
and width-18 mathematical transfer are not a single
native Lean theorem.
