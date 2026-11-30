# Arbitrary zero weights do not repair the distinct disjoint 9+11 fold

Keep all actual old-bank, \(Z_7,Z_8\), scalar exactness,
and chronology hypotheses of the three-copy
[9+11 cap](../dirk14-nine-old-chronological-projection-cap/README.md),
and assume eleven distinct late clocks disjoint from all old
copies. Unlike the earlier notes, the number of zero late
weights is arbitrary. The conclusion is restricted to this
specific folded architecture.

Use the raw action \(A=N^\top\), late weights \(b\), and
raw \(H=D_2\). The dimension cap and Vandermonde proof of
the [earliest-helper packet](../dirk14-nine-old-raw-helper-earliest/README.md)
do not use any number of nonzero weights, except existence
of some nonzero \(b_i X_i\). If none existed, the full scalar
quadrature would be supported on at most the three old
copy clocks and the late origin. Squaring their distinct
active-site hull gives a nonzero nonnegative polynomial of
degree at most eight and zero weighted sum, contradicting
exactness. Thus \(H\ne0\), and the same raw laws hold:
\[
 A(bp)=bJp+HT(p),\qquad T_0=T_1=0,\ T_2=1,
 \deg T_k\le k-2\ (2\le k\le5),\qquad
 A(X^jH)=H R_j,\quad \deg R_j\le j+1\ (0\le j\le2).
\]
The raw cardinal numerator of \(H\) has degree at most two:
\(H\) is nonzero on at least nine of the eleven distinct
late slots, irrespective of the scalar weights.

## Dropping invisible low-read slots only

A slot with both \(b_i=0\) and \(H_i=0\) is invisible in
every listed input \(bp\) and \(X^jH\), and in all their
linear combinations. On these inputs restriction of the
outputs commutes with replacing \(A\) by its retained
principal matrix. That matrix is still lower triangular
in the induced chronological order. The required raw
laws, all subsequent primitive comparisons on these
same inputs, and scalar exactness with \(H\perp BP_7\)
are therefore preserved. This step does **not** assert
preservation of any higher required rooted vector or of
the original tableau solution after deletion. We use it
only on necessary low laws.

Call the other zero-mass slots effective. The first
nonzero-mass slot has \(X=0\) by the two exact scalar
diagonal reads. Every prior slot has \(H=0\) because
all inputs \(bX^2\) seen there vanish. The origin has
\(H=0\) as well. Before two active proper slots have
occurred, a zero-mass slot cannot be effective: with
zero or one nonzero \(bX\) input the exact \(bX\) read
kills the sole possible proper tap, so the \(bX^2\)
read is zero. Thus the effective list begins at origin
and at least two active proper slots. Independently, the
nine nonzero \(H\) entries ensure at least nine retained
proper slots after omission of invisibles. This is why
the local chronology used below cannot run out of rows,
even when much of the signed scalar mass is zero.

If there is no effective helper, all retained weights
are live and the
[ordinary fifth-contact exclusion](../dirk14-nine-old-chronological-projection-cap/fifth-contact.md)
applies with the same scalar positive tests. If the
first helper follows four or more active proper slots,
the
[raw fifth-contact argument](../dirk14-nine-old-one-raw-helper-exhaustion/README.md)
applies at that fifth (active or helper) slot. The two
monomial branches there propagate their exact raw
relation at a first departure regardless of how many
future masses vanish. Their positive scalar tests still
apply to the unchanged \(b,H\). The remaining cases
depend on where the first effective helper appears.

## First effective helper is third proper

Let \(0,r,u\) be the earlier retained scalar sites, and
let \(z\) be the helper. Keep everything raw on the
retained complement \(C\), including any further zero
masses. Let \(\ell\) be the actual helper input row
on these three earlier raw coordinates, divided by
\(H_z\ne0\). For every \(p\in P_5\), \(\ell(bp)=T(p)(z)\).
Set
\[
 S=\frac{X-z}{r-z}H\Big|_C,\qquad
                  A'=A_C+(S-H|_C)\ell .
\]
The added row is zero at origin and \(r\), and from
\(u\) onwards all three selectors are causal. The scalar
inputs vanished at \(z\); the marked inputs \(X^j S\)
did too. By the same exact difference-quotient proof
as the earliest-helper packet, without any conjugation,
\[
 A'(bp)=bJp+S T'(p),\quad
 T'_0=T'_1=0,\quad T'_2=1,\quad T'_3=3r/2,\quad
 \deg T'_4\le1,\ \deg T'_5\le2,\quad
 A'(X^j S)=S R'_j,\ \deg R'_j\le j+1\ (j=0,1).
\]
Every retained \(H\)-live and scalar-zero slot remains
\(S\)-live, since the labels are distinct from \(z\).

If the next retained proper slot is effective zero,
the scalar hull \(M_3=X(X-r)(X-u)\) vanishes on all
earlier scalar donors and has zero self scalar input.
Its read would require \(T'(M_3)=r/2-u=0\).
This ratio is constant, and at the active \(u\) row it
would give \(JM_3(u)=0\), whereas
\(JM_3(u)=u^3(2r-u)/12\ne0\) at \(u=r/2\).
Thus that next slot is active.

Now the first three retained proper slots are active.
Their actual strict contact laws and the nonzero quotient
\[
 \frac{U JM+(JP) T'(M)}{M}
   =\frac{X[X(r^2-4ru+u^2)+ru(r+u)]}
          {10(r-2u)(2r-u)}
\]
are exactly those of the
[strict ordinary core](../dirk14-nine-old-local-second-all-delays/core.md),
with its singular-pivot cases included. Here \(M\) is
the hull of the retained origin and those three proper
labels, \(P\) their actual height interpolant, and
\(U=R'_0-T'(P)\). The denominators and
the nonzero prior heights are guarded by that strict
core proof. An active fourth retained proper slot
already contradicts that core. At an effective zero
fourth slot, the two scalar hull and two marked surplus
reads force \(T'(M)=0,\ W=0\) there, in the notation of
the fourth raw contact proof. The identity
\((1+U')W=U^2-\beta T'(M)\) gives \(U=0\) there, so the
displayed paid quotient vanishes. Its only roots are
zero and the third proper label, not the proposed
separated fourth. There are enough retained slots for
this test by the raw nonzero support bound above.

## First effective helper is fourth proper

The
[fourth raw contact](../dirk14-nine-old-one-raw-helper-exhaustion/README.md)
only uses the first three scalar-live proper rows, the
helper at \(z\), and its immediate retained successor.
If that successor is active the same proof applies.
If it is another effective zero at \(y\), the scalar
hulls and the centered marked comparisons give
\[
 T_m(y)=D(y)=W_f(y)=0 .
\]
Indeed \(bM,bXM\) vanish on earlier donors and both
zero-mass rows; \(qE,XqE\), with \(q=X-z\), vanish
at the first helper and at all earlier donors, so
centering them eliminates the self at \(y\). The exact
commutator identity
\((2\lambda-1)W_f=qW-2\beta D\) now gives \(W(y)=0\),
since \(q(y)\ne0\). Then \(\lambda W=U^2-\beta T_m\)
gives \(U(y)=0\). This conflicts with \(U=a(X-z)\),
\(a\ne0\), already obtained at the first helper.
The monomial alternative \(\beta=0\) was already
excluded there by the first effective helper, with no
assumption on later masses. Thus arbitrary effective
zero positions have all been exhausted.

~~~sh
python replay.py | diff - replay.txt
sha256sum -c SHA256SUMS
~~~
