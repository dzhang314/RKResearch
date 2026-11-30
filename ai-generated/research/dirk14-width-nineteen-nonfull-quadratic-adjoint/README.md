# Real DIRK14 width nineteen: the non-full non-\(C(2)\) entrance has a genuine six-rank quadratic adjoint

**Scope.** Take a real ordinary lower triangular order-14 tableau
on 19 original rows with \(C(2)\) failing and \(E_{11}\) not full.
This structural packet does not assume terminal clock one,
or a normalized reflected Runge–Kutta tableau. Its later
forward exclusions are separate.

## 1. The only ordinary tuple, and legal \(D_1\) surgery

The [original ingress](../dirk14-width-nineteen-original-rank-ingress/README.md)
gives \(f_3=2,\ f_6=6,\ e_6=13\), and the non-full ordinary rank
tuple \((e_7,\ldots,e_{11})=(14,15,16,17,18)\).
Thus \(f_7=7,\ L_7(c)\in F_7\), where \(L_7\) is the fixed
shifted Legendre polynomial normalized to \(L_7(1)=1\).
The actual \(b_s\ne0\) by triangular width-18 trimming.

In original forward coordinates let \(y=1-c\) and
\(D_j=A^{\mathsf T}(b\,y^{j-1})-b\,y^j/j\).
The true physical integration-by-parts error \(D_1\)
annihilates \(E_{12}\). Replace only the actual last row by
\[
                     A'=A-e_sD_1^{\mathsf T}/b_s .
\]
This is lower triangular. Every original rooted stage
input through grade 13 stays **exactly** unchanged:
each new use of \(A\) at that grade or lower is on a
previous genuine input of grade at most 12, killed
by \(D_1\); all products inherit the same equality.
In particular original \(c,g=Ac-c^2/2\), all indicated
ranks and order 14 are unchanged. Direct substitution
gives \(D'_1=0\). We now work in this representative
and drop primes. Its literal \(a_{ss}=y_s\) by \(b_s\ne0\).

## 2. The actual terminal cannot have reflected clock zero

If \(y_s=0\), then \(Ae_s=0\), the literal first reversed
row of the transpose is zero, and all relevant scalar
adjoint defects are terminal-zero. The actual \(e_s\)
cannot belong to \(E_7\): its \(7+6\) pairing would make
\(F_6\) terminal-zero, and \(F_7=F_6+C F_6\) by the
unit rank and the outgoing noninvariance of \(F_6\).
That would make \(L_7(c_s)=1\) terminal-zero as well.
Therefore \(M_6^0=(\operatorname{Ann}E_7)^0\) has
dimension four in this case.

If \(D_2=0\), the
[terminal-zero cubic no-go](../dirk14-width-nineteen-full-eleven-forces-marked-c2/README.md),
§1, applies independently of the total ordinary rank:
first reverse clock/row zero, both leading defects zero,
and actual \(M_6^0\) rank four. If \(D_2\ne0\), the word
flag starts already at terminal-zero \(M_2^0\) with rank
at least one and grows strictly to \(M_6^0\). Indeed a
stall is clock- and transpose-invariant, kills the sum,
and contains \(D_2,D_3\) (also at a stall between two
and three). The same-clock causal quotient would have
incompatible first nonzero scalar diagonals. This would
force five terminal-zero ranks, again impossible.
Hence \(t=y_s\ne0\). This conclusion is already a fact
about the original clock since the surgery kept \(c\).

## 3. Exact true spaces, including the additional seventh grade

Use reverse physical order, \(v=b,\ Y=\operatorname{diag}y\),
and \(N\) the actually reversed transpose.
Let \(d=D_2\), with first reverse entry \(v_1 t^2/2\ne0\)
because \(N_{11}=t,\ v_1=b_s\ne0\).
For \(2\le j\le7\) put \(M_j=\operatorname{Ann}E_{13-j}\)
without the zero-terminal restriction. The actual ranks
give exactly \(1,2,3,4,5,6\). These are the true usable
annihilators: \(D_j=N(Y^{j-1}v)-Y^j v/j\) is in \(M_j\),
both \(Y,N\) advance the flag, and the words on \(d\)
of length at most \(j-2\) fill each space by no-stall.
Nothing is obtained by pretending that the physical
reverse has ordinary RK order.

There are at least six distinct actual \(d\)-support
clocks. The local and two-clock exclusions of the
[published quadratic boundary](https://github.com/dzhang314/RKResearch/blob/0ef494596e08c44587f4dd0613989f404cce9539/ai-generated/research/dirk13-real-seventeen-quadratic-adjoint-flag/README.md)
use exactly \(D_1=0,\ t\ne0,\ d_1=v_1t^2/2\), the ranks
\(1,2,3,4,5\) through \(M_6\), and scalar moments through
12 (only 10 after the singleton repair). These hold here.
They do not use the original physical width or \(C(2)\)
in their reverse projections. Their genuine head inputs,
same-clock repairs and synthetic origin transfer as
separate linear systems with exact original moments.
If the number \(r\) of \(d\)-labels is three, four, or
five, the actual \(d\mathcal P_{r-1}(Y)\) already fills
\(M_{r+1}\), making it invariant with a unit next step.
The weighted two-detector cut applies with profiles
of degree at most four, and the *actual* \(M_7\) for
the new \(r=5\) case. This is a contradiction.
Thus \(r\ge6\) and Vandermonde gives the exact genuine flag
\[
                         M_j=d\mathcal P_{j-2}(Y),\qquad 2\le j\le7.
\]

One short physical consequence is useful independently.
At each of the first **three distinct nonzero b-live**
reverse clocks, its first b-live row also has \(d\ne0\).
If that row at \(w\ne0\) were d-clean, use a scalar input
\[
         p(y)=(y-w)\prod_{\text{earlier nonzero live }u}(y-u)^2
\]
and multiply by \(y\) if the prior scalar prefix includes
a live origin. Its degree is at most six. The actual
\(v p(Y)\) vanishes throughout the prefix, including all
vertical rows. The true primitive error is in \(M_7=dP_5\),
hence is zero at this d-clean row. This would make
\(Jp(w)=0\) since \(v_i\ne0\).
Its integrand has strict sign except at finitely many
points between 0 and \(w\), for either orientation,
contradiction. This conclusion is about actual rows;
repeated weights and verticals are not silently deleted.

### Replay boundary

The input proof identifiers and the original ingress are
pinned byte-for-byte. The module-style scalar lemma verifies
the last-row cancellation and finite reverse-rank window.
The actual rooted surgery, Hermite weights and published
low-label chronology are mathematical.

