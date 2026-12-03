# A one-clock offseed row is inactive at reverse rank seven and seven seed labels

Let an original strictly explicit 25-stage tableau have ordinary
rooted order sixteen over a field with \(16!\ne0\).
Use rooted grades equal to tree size minus one, full and pure
spaces \(E_j,F_j\), and the actual reflected monomial flags \(L_j\).
Let \(c=A\mathbf1,\ y=1-c,\ N=A^{\mathsf T}\), let \(Y\) multiply
pointwise by \(y\), and set \(s=Nb-yb,\ d=2N(yb)-y^2b\).

Assume \(f_8=9,\ s=0,\ \dim L_6=7\), and exactly seven distinct
numerical labels on the physical \(d_i\ne0\) rows. Put
\[
 S_0=\{i:d_i=0\},\qquad D_j=dK[Y]_{\le j-1}(y),\qquad
                              L_6=D_6+K\ell .
\]
Suppose \(\ell|_{S_0}\ne0\) and its support lies at one
numerical clock \(\xi\). Then every actual \(w\in F_7\)
satisfies \((bw)|_{S_0}=0\). In particular no active
one-live-clock offseed read can survive, even without
a positive first polynomial fit or a graph assumption.
This does not exclude a monochromatic extra row that
is pure-inactive, or a multicolour row.

## 1. An actual active row would enlarge the invariant seven-fibre band

The [backward census](../erk16-width25-eighth-nine-backward-census/README.md)
gives \(L_6=E_8^\perp\), \(b_t\ne0,\ y_t=d_t=0\),
and the literal \(e_t\in E_8\). It also shows \(f_6=6\)
at exactly seven seeds. In addition the
[paid literal double jump](../erk-written-even-literal-all-fields/README.md)
and strict pure growth give \(f_7=7\). The
[paid forward outgoing gain](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean)
at grade six excludes invariance of \(F_6\) at this
single step, so \(F_7=F_6+YF_6\).

Suppose some \(w\in F_6\) gives \(u=bw\) with
\(u|_{S_0}\ne0\). This row belongs to \(E_8^\perp=L_6\)
by the actual paid product, as does \(Yu=bYw\)
since \(Yw\in F_7\) and \(7+8+1=16\).
On \(S_0\), \(u\) is a multiple of the nonzero
restriction of \(\ell\), so \((Y-\xi)u\) vanishes
on \(S_0\). In \(D_6+K\ell\), the only rows with
zero offseed part are in \(D_6\), because the
generator \(\ell|_{S_0}\) is nonzero. Hence
\((Y-\xi)u\in D_6\) exactly.

The original band \(D_7\subseteq L_7\) has rank seven:
evaluation through degree six on the seven different
seed labels is bijective. It is \(Y\)-invariant
because its coefficients on every original seed
fibre already give all scalar reads at that value,
with the fixed physical \(d_i\) as factors. This
does not collapse any equal-clock physical rows.
The space \(U=D_7+Ku\) is in the original \(L_7\),
has dimension eight (the \(u\)-restriction offseed
is nonzero), and is \(Y\)-invariant by
\((Y-\xi)u\in D_6\).

## 2. The original paid rank cap contradicts that invariant subspace

Apply the
[paid ordered nodal gain](../erk-native-paid-reverse-clock-gain/RKPaidOrderedNodalGain.lean)
with the backwards physical chronology, the true
transpose \(N\), base vector \(b\), subspace \(U\),
target \(L_8\), and gain \(r=4\). This uses the
subspace version of the theorem; the whole \(L_7\)
need not be invariant. In detail:

* The original flag recursion gives \(U\subseteq L_8\)
  and \(N U\subseteq L_8\). The true clock invariance
  gives the numerical fibre masks on \(U\) by finite
  interpolation; they act on each original row.
* Every \(U\)-row kills the constant \(1\), since
  \(U\subseteq L_7\subseteq E_7^\perp\) by the
  [actual flag budget](../../lean/RKCert/ReviewedNative/ReverseFlag.lean).
  Thus the [reflected failed-block detector](../../lean/RKCert/ReviewedNative/ReverseClockGain.lean)
  earns at least four unmatched nonzero clock blocks,
  with \(2r=8\le16\).
* Each required actual primitive discrepancy for
  \(\deg P+1\le2r=8\) is in \(L_8\), by the
  [paid reverse primitive theorem](../erk-native-paid-primitive-and-physical-reverse-port/RKPaidReversePrimitiveFlag.lean)
  at flag index eight (its payment \(8+1\le16\)).
  All the needed integers are units in \(K\).

The resulting lower bound is \(\dim L_8\ge8+4=12\).
But \(L_8\subseteq E_6^\perp\) by \(6+8+2=16\),
and its rows vanish at \(t\): the literal last
column of \(A\) is zero and all reflected primitive
seed rows are terminal-zero at \(y_t=0\), so the
flag recursion preserves this restriction.
The [paid live endpoint exclusion](../../lean/RKCert/ReviewedNative/EndpointCauchy.lean)
gives \(e_t\notin E_6\) because the terminal is
live at \(c_t=1\) and \(2\cdot6+1\le16\).
Evaluation at \(t\) is thus a nonzero functional
on \(E_6^\perp\). On the other hand
\(\dim E_6=f_6+7=13\): the seven scalar powers
through degree six are independent modulo \(F_6\)
by the original paired scalar moments through
degree twelve and the paid Cauchy matrix.
Consequently the terminal-zero part has dimension
\(25-13-1=11\), contradicting twelve.

We have proved \((bw)|_{S_0}=0\) on \(F_6\), and its
one actual clock mark still has zero offseed product.
Their span is \(F_7\), giving the stated result.
