# Truthful-midpoint F9/R6 seven-Lobatto folds cannot reach ordinary order twelve

This is a different 20-stage attempt from the
[no-midpoint quartic F8/R6 family](../erk12-twenty-f8-r6-quartic-exhaustive/README.md).
Retain the nine genuinely truthful forward rows of the
[published 21-stage method](../erk12-twenty-one-real/README.md),
including its actual midpoint, and a cubic six-row reverse
bank. Try one of two stage counts:

* **Seven raw scalar rows** at the seven Lobatto clocks,
  including one midpoint that may transmit. The two exterior
  quadrature endpoints fold with the forward endpoints.
  The count is \(9+12+7-6-2=20\).
* **Eight raw scalar rows** at the same seven distinct clocks
  with one repeated site, and a *nontransmitting midpoint*
  copy folding literally into the actual forward midpoint.
  Two nontransmitting endpoint copies fold as usual and
  the six negative old rows fold with assigned scalar copies
  of matching clock. The count is \(9+12+8-6-3=20\).
  If an endpoint is repeated, its additional copy may
  transmit and does not need to fold.

Both are ruled out, for all permutations of scalar chronology
and either sign of the pair masses or individual scalar split
masses. This is not a no-go for another extra fusion in an
eight-distinct-node scalar bank or an alternative datum that
changes the genuine forward or reverse low truth.

## Actual low and paired shape requirements

Use the true forward decoder \(D_F\) of degree four, with
truth through size five, the actual size-six excess space
\[
 U_6=\langle h_0,h_1\rangle,\qquad
 h_0=X(X-1)(2X-1),\quad h_1=h_0(2X-1)^2 ,
\]
and the actual size-six plus prime size-seven space
\(U=h_0\mathbb R[X]_{\le3}\).
These are original rooted spans, not nominal free moments.
For each size-six source \(h=\rho_t\) the true unary parent
\(\rho_{[t]}\) vanishes at the two endpoints and has midpoint
value \(I_{1/2}h\). The replay checks these facts on the
literal rational nine rows. Therefore modulo \(U\) the
true unary source is \((I_{1/2}h)K_*(X)\) for
\(K_*=4X(1-X)\).

Use six actual strict old reverse rows with cubic decoder
\(D_R\) true through word length three, true fourth-word
endpoint values, and literal old endpoint evaluations.
The [reverse structural proof](../erk12-twenty-f8-r6-prefixed-span-forced/README.md)
gives both old primitive endpoint identities and the full
actual fourth plus clock-prefixed span \(B_5\).
The actual fourth-word excess span \(V\subset B_4\) has
dimension at least two. It is not restricted to a nominal
conventional two-generator choice.

The physical mechanism is the published signed splice:
old positive/negative copies have identical reverse
incoming rows and equal-opposite masses. For each old clock
on the scalar mesh, choose one matching scalar copy for
the negative old fold. The reciprocal normalization of
its actual reverse innovation makes normalized outgoing
columns equal, so the weighted transpose gives equal
primal rows. Different choices at a duplicated site do
not change scalar reverse word values, since actual old
pair responses agree. Nontransmitting scalar columns
have zero incoming suffix part in the transpose. Their
primal forward attachments are the true \(I_xD_F\).
Thus they fold literally at \(x=0,1\), and at
\(x=1/2\) with the actual ninth row if that midpoint
column is nontransmitting. None of these folds is
inferred only from equality of clock.

Let \(m=1/2,\ x_i=1-y_i\) on each raw scalar copy,
with actual nonzero \(\lambda_i\), and define
\[
 \delta_i(\sigma)=-I_{y_i}\sigma+
                  \sum_{j<i}\Gamma_{ij}\sigma(y_j),\qquad
 C_{h,j}=\sum_i\lambda_i h(x_i)\Gamma_{ij},\qquad
 K_h(j)=C_{h,j}/\lambda_j-I_{x_j}h .
\]
The last quantity is the actual primal incoming
error for a true size-six source on the scalar suffix
and can be extended linearly across \(U_6\).
The two equivalent scalar functionals at supported grades are
\[
 {\cal E}_f(p)=\sum_i\lambda_i f(x_i)\delta_i(p)
            =\sum_i\lambda_i K_f(i)p(y_i),
 \qquad K_f(i)=C_{f,i}/\lambda_i-I_{x_i}f.
\]
These follow by true quadrature and polynomial Fubini,
even for duplicate rows. Nominal scalar values and
one-step primitives are true for all shorter words;
signed old pairs cancel.

Assuming order twelve, the original trees with one high
child and the outside leaf/unary contexts yield
\({\cal E}_{U}(V)=0\) and \({\cal E}_{U_6}(B_5)=0\).
Here length-four context tests act on actual size-six
and size-seven nonunary sources. The additional length-five
clock-prefixed tests act on size-six sources; the first
leaf addition increases its source grade by two, so the
later true residues have short paid contexts. The true old
combined span is \(B_5\). Both restrictions follow with no
shortage of rooted conditions: total grades are \(n+d+1\),
and no two error children can occur for \(n\ge6\) and total
grade at most twelve. For an innermost *primitive* at the
higher context, the size-six source and its actual unary
parent instead occur **together**. With the old primitive
endpoint identity, the paired equation for every \(h\in U_6\)
and \(\sigma\in V\) is
\[
 0={\cal E}_h(Y)\int_0^1\sigma+
 \sum_i \bigl[
 C_{h,i}+\lambda_i((I_m h)K_*(x_i)-I_{x_i}h)\bigr]\delta_i(\sigma).
 \tag{1}
\]
The old length-five primitive discrepancy has endpoint
values \(0,\int\sigma\); modulo \(B_5\) it contributes
\(Y\int\sigma\). One extra primitive reads the actual
scalar disturbance \(\delta(\sigma)\) through the
literal \(\Gamma\), giving the \(C_h\) term. The actual
unary parent modulo \(U\) gives the remaining
\(I_mh\,K_*\) contribution. This is a necessary true
paired condition, not a separate vanishing assumption
on the two constituents.

## Aggregate profiles on the true seven distinct nodes

For endpoints and at most seven distinct scalar sites,
degree eleven forces exactly seven live labels:
with at most four nonendpoint labels, the polynomial
\(X(1-X)\prod_j(X-x_j)^2\) of degree at most ten would
integrate positively and vanish at every read.
The five nonendpoint labels are exactly the roots of
the monic \(G_5\) for \(X(1-X)dX\), by the degree-eleven
nodal orthogonality. The sums of raw copy masses at each
label are the unique cardinal Lobatto weights, all
nonzero. In particular the endpoint and midpoint weights
are \(1/42\) and \(128/525\).
Thus any eight-row encoding with repetitions in this
chart repeats exactly one of the seven labels.

For \(\sigma\in V\), the \({\cal E}_U(V)=0\) equations give
\[
        \sum_{i:x_i=x}\lambda_i\delta_i(\sigma)=0
           \quad\text{at each of the four off-midpoint
                    nonendpoint labels }x .
 \tag{2}
\]
Indeed \(U=h_0\mathbb R[X]_{\le3}\) evaluates with full
rank there and vanishes at endpoints and at every midpoint
copy. At a singleton off-midpoint label, its own \(\delta\)
is zero.

For \(h\in U_6\), average \(K_h\) at each of the five
nonendpoint labels with the actual signed copy masses.
Write this aggregate profile as \(\bar K_h(x)\).
The \(B_5\) tests pay weighted orthogonality against
\(\mathbb R[X]_{\le3}\) under \(X(1-X)dX\).
Its interpolant has degree at most four, and the Lobatto
rule is exact for all products in this orthogonality
calculation. Thus
\[
        \bar K_h(x)=\kappa_h G_4(x)
\]
for the monic degree-four orthogonal polynomial \(G_4\)
of that measure, with all \(G_4\) values at these labels
nonzero. No sign hypothesis on the individual copy
weights is needed. When both endpoint labels are silent,
their \(K_h\) shadings are zero by \(\int h=0\), hence
\[
 {\cal E}_h(Y)=\kappa_h u_0,\quad
 u_0=\int_0^1(1-X)G_4(X)\,dX-G_4(0)/42=1/4410 .
 \tag{3}
\]
The exact integrations also give
\[
 I_Xh_0=X^2(X-1)^2/2,\qquad
 \frac{I_Xh_1}{I_Xh_0}=\frac{1+2(2X-1)^2}{3}.
 \tag{4}
\]
The midpoint ratio \(1/3\) differs strictly from that
of any off-midpoint nonendpoint node. These are genuine
values of the actual antiderivatives, not a numerical
separation.

## Cases for the duplicated label

**No off-midpoint nonendpoint repetition and silent endpoint
labels.** This includes seven raw scalars (midpoint can
transmit) and a duplicated midpoint with at least one silent
copy. The last nonendpoint off-midpoint site \(a\) in
reverse chronology is a singleton. Its column has
\(C_{h,a}=0\), since every possible later receiver is at
an endpoint or midpoint, where \(h\) vanishes. Thus
\(\kappa_h=-I_{x_a}h/G_4(x_a)\). At most one midpoint copy
transmits. If there are two silent midpoint copies choose
either for the following nominally active label. The
aggregate midpoint column payout implies
\[
 C_{h,\mathrm{active}}=\lambda_m[\kappa_h G_4(m)+I_m h],
\]
where \(\lambda_m=128/525\) is the total midpoint mass.
In (1) all off-midpoint terms vanish by (2), the endpoint
terms vanish, and the midpoint bracket is its \(C_h\)
because \(K_*(m)=1\). Hence
\[
 0=\kappa_h u_0\int\sigma+
       \lambda_m[\kappa_h G_4(m)+I_m h]\,
                \delta_{\rm active}(\sigma).
\]
The two genuine \(h_0,h_1\) equations are independent
in these two quantities by (3),(4), \(\lambda_m\ne0\),
and \(\kappa_{h_0}\ne0\). They force \(\int\sigma=0\)
on \(V\).

**One repeated off-midpoint nonendpoint label.** The unique
midpoint is silent, so
\(\kappa_h=-I_mh/G_4(m)\).
If the last off-midpoint row were a singleton it would
give another ratio at that site, impossible by (4).
Thus the last off-midpoint row is the later copy of the
repeated label \(p\). Take the genuine combination
\(h_\dagger=h_1-h_0/3\) with \(I_mh_\dagger=0\).
Its aggregate \(\kappa\) is zero, and every actual \(K\)
value is zero outside the pair at \(p\). Its later
copy has \(K=-I_ph_\dagger\ne0\) because \(C_h=0\)
there and \(p\ne0,1,m\). Its two raw weighted
\(K\) values sum to zero.
In (1) the unary midpoint coefficient \(I_mh_\dagger\)
is zero and \({\cal E}_{h_\dagger}(Y)=0\), so the pair
specifically forces the two \(\delta(\sigma)\) values
at \(p\) to be equal. Equation (2), with nonzero total
\(\lambda_p\), forces each of them to vanish separately.
Now all off-midpoint \(\delta\)'s are zero. Apply (1)
with the actual \(h_0\). The midpoint bracket vanishes
by silence, and the endpoint brackets vanish too.
Equations (3),(4) give \(\int\sigma=0\) on \(V\).

**Repeated endpoint.** All nonendpoint labels are
singletons and the midpoint is silent, so again
\(\kappa_h=-I_mh/G_4(m)\). The last singleton
off-midpoint column has \(C_h=0\) regardless of later
endpoint-copy transmissions, because \(h\) vanishes at
both endpoints. Its two \(h_0,h_1\) ratios already
contradict (4). Here (3) and the high paired equation
are not needed, so a transmitting extra endpoint copy
has not been excluded by an unnecessary premise.

In the first two cases, \(V\) has dimension at least two
and lies in the two-dimensional zero-mean plane in
\(B_4\), so contains the cubic
\(\sigma=(Y^2(Y-1)^2)'\).
At the **first** off-midpoint nonendpoint reverse row,
its paid actual \(\delta(\sigma)=0\) cannot use an earlier
off-midpoint predecessor. The only other possible clocks
are the endpoints and midpoint, where this actual \(\sigma\)
vanishes. Its first primitive is
\(I_y\sigma=y^2(y-1)^2\ne0\), contradiction.
This applies whether or not a midpoint copy preceded
that receiver, and even if two midpoint responses at
higher words differed. Thus no stated folded chart
reaches ordinary order twelve.

## Replay

Run **SYMPY_GROUND_TYPES=flint python3 -B verify.py**
with SymPy and the prior stage-mixing packet as a sibling,
then **sha256sum -c MANIFEST.sha256**. The actual forward
source replay is exact rational and the signed scalar
argument is purely symbolic. No new ordinary upper bound
or native theorem is asserted.
