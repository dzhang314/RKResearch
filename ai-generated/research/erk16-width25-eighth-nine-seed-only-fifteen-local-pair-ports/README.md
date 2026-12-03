# Physical pair ports on the localized fifteen-label seed-only graph

Consider an original strictly explicit 25-stage Runge–Kutta
tableau of ordinary rooted order sixteen over a field with
\(16!\ne0\). Use original rooted grades, \(c=A\mathbf1\),
\(y=1-c\), \(N=A^{\mathsf T}\), \(s=Nb-yb\), and
\(d=2N(yb)-y^2b\). Assume \(f_8=9,\ s=0\), exactly fifteen
numerical seed labels on seventeen original nonzero-\(d\)
rows, and
\[
                      E_8^\perp=D_6+K\ell,\qquad
                      D_6=dK[Y]_{\le5}(y)
\]
supported solely on the physical seeds, with the extra
row \(\ell\) supported inside one actual seed fibre of
clock \(\xi\). Assume the actual \(F_5\) polynomial seed
trace away from that fibre has rank two, and its extra
read is active and is determined by that trace.
Assume three physical nonorigin, nonterminal blind
zero-seed \(yb\)-zero rows. These are physical hypotheses;
this packet proves the genuine paired support and ports,
not a stage-count exclusion.

## 1. Both row indices and the signed pair are earned

The [localized extra classification](../erk16-width25-eighth-nine-seed-only-activated-extra/README.md)
shows that all fifteen original signed \(d\)-pools are
nonzero, and that the localized extra needs at least
three physical rows in its fibre. This part uses only the
paid scalar budgets and actual activation, not
characteristic-zero arithmetic. Since \(m=17,n=15\),
the fibre at \(\xi\) is exactly triple and the other
fourteen seed fibres are singletons.

The literal terminal and actual pure ranks \(5,6,7\)
and clock spans are as in the
[original backward census](../erk16-width25-eighth-nine-backward-census/README.md)
and the [literal ordinary-fit ingress](../erk16-width25-eighth-nine-literal-offseed-fit/README.md).
The paid \(dw\) product for \(F_5\) gives
\(dw=dQ_w(y)+\lambda(w)\ell\) with \(\deg Q_w\le5\).
The top-degree marked comparison away from \(\xi\)
gives the rank-two basis \(Q_*,YQ_*\), \(\deg Q_*\le4\),
with a common rank-three invariant polynomial-trace
kernel \(U\) at \(F_5,F_6\). The extra coefficients
of its two basis lifts are \(\lambda_*,\xi\lambda_*\),
with \(\lambda_*\ne0\): the actual joint graph remains
a graph on \(F_6\) because the seed polynomial trace
already gains the available one dimension.

There is a true \(F_4\) lift \(w_0\) of \(Q_*\).
Indeed the \(F_4\) trace can only be its base line,
since \(YF_4\subseteq F_5\) and the top affine member
would mark out of the \(F_5\) trace. If this trace
were zero, \(F_4=U\) would be rank three and invariant,
contradicting the
[paid incoming grade-three gain](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean)
of two on top of \(f_3\ge2\).

For each row \(k\) of the triple put \(v_k=\ell_k/d_k\).
All three pairings of \(\ell\) with \(1,w_0,w_0^2\)
are zero, since \(w_0\in F_4\) and the pure square
has grade at most eight. On the triple
\((w_0)_k=Q_*(\xi)+\lambda_* v_k\). Removing the
constant terms from these three equations successively
gives
\[
             \sum_{k:\ d_k\ne0,\ y_k=\xi}d_k v_k^a=0
                                                      \quad(a=1,2,3).
\]
The at-most-three distinct nonzero \(v_k\) values
have separate zero signed \(d\)-pools by Vandermonde
on these first powers. Each such value needs at
least two actual rows. Because the whole triple
has nonzero signed \(d\)-pool, there is exactly one
nonzero value, on exactly two rows \(i<j\); the
third has \(v_k=0\). The two entries \(d_i,d_j\)
are nonzero and opposite, and the same is true of
\(\ell_i,\ell_j\). In particular every \(E_8\) column
has equal physical reads at \(i,j\).

Moreover \(\ell\in E_9^\perp\):
\(\lambda_*\ell=dw_0-dQ_*(y)\), where the first
summand annihilates \(E_9\) at paid size
\(4+9+3=16\), and the second does so by
\(\deg Q_*\le4\) and the true \(d\)-budget through
grade thirteen. Let \(B=b_i+b_j\).
We next show \(B\ne0\), \(\xi\ne0\), and the
original pure \(F_7\) reads vanish at both rows.

## 2. Exact unmasked ports and the nonzero pair

Write \(Q=Q_*\) and \(V=Yb(Q(y)-w_0)\) for the
raw quartic contrast. At every seed outside the
pair its physical entry is zero. At an offseed
row, its only nonzero possibility is at
\(J=\{k:d_k=0,\ y_kb_k\ne0\}\), with value
\(y_kb_kQ(y_k)\): the actual \(bF_7\) rows are
seed-supported as they belong to \(E_8^\perp\).
The true next affine lift gives \(Ybw_0=bw_1\)
by matching all original seed reads and offseed
vanishing, and \(Y^2bw_0=bYw_1\in E_9^\perp\).
The \(bw_1\) identity also pays the scalar
moments of \(bw_0\) through degree eleven.
Consequently
\[
                       \sum_k V_k R(y_k)=I_{0,1}(Y R Q)
                                   \qquad(\deg R\le10).
                                                               \tag{1}
\]

For a true reverse test \(\deg R\le1\), the
subtracted row \(Y R(y)bw_0\) is in \(E_9^\perp\),
so its transpose is in \(E_8^\perp\).
The ordinary monomial primitive discrepancy
for \(bYRQ\) is in \(L_6\subseteq E_8^\perp\)
by \(\deg(YRQ)\le6\) and the
[original paid reverse law](../erk16-paid-physical-weak-ingress/README.md).
Each discrepancy is therefore zero at every
offseed row and has sum zero across \(i,j\),
because both \(d\) and \(\ell\) have opposite
pair entries at their common clock. In
particular
\[
 \begin{split}
 (N(R(y)V))_k&=b_k I_{0,y_k}(YRQ) \qquad(k\in J),\\
 (N(R(y)V))_i+(N(R(y)V))_j&=B I_{0,\xi}(YRQ).
 \end{split}                                                   \tag{2}
\]

If \(B=0\), the pair part of \(V\) is a scalar
multiple of \(\ell\), since its scalar
multiplier is the same at both sites and
their output weights are opposite. If \(\xi=0\)
the pair part is zero directly. Subtracting
it in either case changes no scalar or
offseed reverse moment: its scalar pool is
zero, and \(N\ell\in E_8^\perp\), with the
multiplier constant at that one label.
The remaining contrast is confined to \(J\).
The usual weight-\(Y\) Cauchy hull excludes
at most three numerical contrasts; the
[paid low-degree weak-four](../erk16-paid-low-degree-weak-ports/README.md)
and [paid quartic weak-four](../erk16-paid-weak-four-quartic-second-stop/README.md)
exclude four by the original stops from (2).
Five offseed contrasts are impossible with
seventeen seed rows, three blind rows and
the terminal. Thus \(B\ne0,\ \xi\ne0\).

For every \(w\in F_7\), \(bw\in E_8^\perp\)
has pair sum zero, while \(w_i=w_j\) by the
paid pair equality. Hence \(Bw_i=Bw_j=0\),
and \(w_i=w_j=0\). In particular
\(Q(\xi)=-\lambda_*v_i\ne0\).

## 3. True chronological consequences and forward masks

Since \(\ell\) is a nonzero multiple of a
physical coordinate difference and is
already in \(E_9^\perp\), the difference
of the original matrix rows satisfies
\[
                       A_{j,*}-A_{i,*}\in E_8^\perp .
\]
This difference is seed-supported, so for
every original offseed \(k\) with \(k\ge i\),
\(A_{j,k}=A_{i,k}=0\) by strictness.
It also has pair sum zero. The two
diagonal entries and \(A_{i,j}\) are
zero, so the remaining pair-coordinate
entry is \(A_{j,i}=0\). These are actual
tap equalities, not a merged-row model.

In a surviving tableau at most five of
the fifteen singleton seed labels can
have their physical singleton after \(j\).
Otherwise write the row difference as
\(dP(y)+\beta\ell\), \(\deg P\le5\). Six
such future singleton zeros force \(P=0\);
its actual coordinate at \(j\) then
forces \(\beta=0\). The two complete
original rows would be equal, so deleting
the later duplicate and redirecting its
future taps and weight to the earlier
identical row preserves every rooted
weight by induction and preserves strict
explicitness. This contradicts the
[paid width-24 exclusion](../erk16-arbitrary-ring-floor25/README.md).
Thus at least ten singleton seed rows
strictly precede the later pair member.
The chronology of the two physical pair
members themselves is not identified.

Finally let \(R\) have degree at most two.
The true \(A(R(y)w_0)\) and the scalar
primitive defect of \(RQ\) are in \(F_7\)
by \(w_0\in F_4,\ \deg(RQ)\le6\) and the
[paid forward primitive theorem](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean).
They vanish at every \(J\)-site and both
pair members. The zero-mass compensated
blind space of rank three equals \(U\),
since the graph makes the common
three-dimensional trace kernel seed-null
and zero on \(J\). Thus arbitrary blind
entries can be represented there, and
their advances are in \(F_6\), vanish at
these receivers, and any terminal
compensation costs no \(A\)-read.
In the actual difference \(R(y)(Q(y)-w_0)\)
the only remaining source sites are
\(J\), the physical pair, and possibly
a dead offseed origin. At the former
sites the read is \(R(y_k)Q(y_k)\),
including either pair member even if
its individual \(b_k\) is zero. At a
dead offseed origin the possible read
is \(R(1)Q(1)\), removed by a factor
\(Y-1\) when needed. Strictness therefore
pays the true stopped left primitive
\(I_{y_i,1}(RQ)\) at any of the stated
receivers when its earlier source labels
are killed by the multiplier. This is
the forward interface used by the two
separate numerical contrast-count exits.
