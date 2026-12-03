# An exact 19-stage real order-ten continuation of the centered-fifth head

This is a strict **19-stage real tableau of exactly order ten**. It
keeps the head, scalar mesh and actual centered fifth input of the
[pinned order-eight control](../erk12-f9-centered-fifth-retained-endpoint-eight),
but replaces the actual strict raw block to pay all original order-ten
conditions. It also pays the same four specified original centered
square conditions of sizes eleven and twelve. It is not a 19-stage
order-eleven or order-twelve method, and makes no ERK12 bound claim.

## 1. The real coefficient algebra and the physical tableau

The original nine-row head \(A_F\) has literal decoder \(D_9\) through
size five, with incoming integration and evaluation at \(0,1,\sigma\).
Use the larger real sextic branch of the pinned F9 head and put
\[
 K_3(X)=X(X-1)(X-\sigma),\qquad Jf(X)=\int_0^X f(u)\,du .
\]
The actual old size-six source space \(H_6\) is spanned by the two
head profiles called mean and defect in that packet. Its old center
\(\psi_F\) is an actual difference of size-normalized size-five
profiles. The row \(\chi\) kills every through-four profile and the
fifth bush, with \(D_9\psi_F=0\) and \(\chi\psi_F=1\).

The original ten raw clocks \(X\) consist of eight reflected sites
(with radii \(1/10,1/5,3/10,r\)), followed chronologically by
\(1-\sigma,1\). The old and raw rows at 1 split its scalar mass but
are physically distinct. All 19 rows are retained. Use the unchanged
exact scalar degree-eleven rule, raw masses \(\lambda\), and the
centered column \(q\). The first eight entries of \(\lambda\odot q\)
are proportional to the leading Lagrange coefficients on those
eight clocks. The remaining two entries of \(q\) are zero. The
following identities hold on the chosen real branch:
\[
 \lambda^{\mathsf T}X^j q=0\quad(0\le j\le6),\qquad
 \lambda^{\mathsf T}q^2=\lambda^{\mathsf T}Cq^2=0,
\]
where \(C\) is the diagonal raw clock matrix, \(X^j q\) denotes
\(C^jq\), and the square is coordinatewise.

Here the scalar square is also checked in an exact algebra.
File \(\texttt{alg.py}\) clears the original even-cardinal square
equation in \(y=r^2\). Its raw numerator has degree five. Exactly
the three known factors \(y-1/100,\ y-4/100,\ y-9/100\) are
removed; the pinned interval excludes all three and every divided
site or mass denominator. The residual quadratic yields a monic
quartic in \(r\) over the head's exact sextic field. This
24-dimensional rational quotient is sufficient even without proving
irreducibility of the quartic: evaluation at the certified real
\(r\) is a homomorphism, and every inverse in the construction is
checked to be a unit before use. The radius and head intervals are
refined independently in \(\texttt{literal.py}\).

Use the genuine raw attachment
\[
             A_{\mathrm{raw},F}=(I_X-BE)D_9+q\chi ,
\]
where \(E\) is evaluation on the raw clocks, \(I_X=EJ\), and \(B\)
is the new strict trailing block. This preserves all raw profiles
through five, since \(\chi\) kills the four lower grades and the
decoder is exact there.

## 2. Chronological exact solve and payment inventory

Write \(W=\lambda^{\mathsf T}(1-C)\) and prescribe the actual first
adjoint \(\lambda^{\mathsf T}B=W\). Define
\(W_2=WB,\ V_2=\lambda^{\mathsf T}C^2B,\ W_3=W_2B\).
The \(W_2\) solve on the first eight raw donors pays
\(K_3\mathcal P_4\) and \(q,Cq,C^2q\); the last two entries are
zero. The last three entries of \(V_2\) are
\[
       W_7-(1+X_8)(W_2)_7,\qquad W_8,\qquad 0
\]
with zero-based raw indices. This is the actual strict two-donor
suffix identity, using \(X_9=1\); the chosen six earlier entries
pay \(K_3\mathcal P_3\) and \(q,Cq\). The last four entries of
\(W_3\) are \((W_2)_7 B_{7,6},0,0,0\), with \(B_{7,6}\)
forced by those same literal third-last-column equations for the
first three covectors. The first six entries of \(W_3\) pay
\(K_3\mathcal P_3\) and \(q,Cq\). Every old target is the integral
of the true continuous word, with \(B\) replaced by \(J\).

For each donor column, impose the actual rows
\[
  (\lambda^{\mathsf T},W,\lambda^{\mathsf T}C^2,W_2)B
                      =(W,W_2,V_2,W_3).
\]
Use the bottom four receivers where available and smaller strict
suffix systems otherwise. The remaining 15 chosen earlier taps
are varied together with compensating changes on those same four
later receivers in each column, so all four row identities stay
fixed. Solve the 13 remaining linear equations: actual words
\(BBBB,CCBB,BBCB,CCCB\) on the two \(H_6\) inputs and \(q\), and
the actual nested square below. The fixed independent nine-row,
nine-column minor determines nine taps, leaving six set to zero.
All 13 equations are then checked in the original systems, not
inferred from dimension. All causal solves and their 79 pivots,
the strict 19-row reconstruction, and original raw row sums are
checked exactly by \(\texttt{exact.py}\).

In total the exact replay checks **76** identities:

- For words of length \(d=1,2,3,4\) ending in \(B\), apply the
  raw word from \(\lambda^{\mathsf T}\) to the evaluation of
  \(K_3\mathcal P_{6-d}\) at \(d\le3\) and of \(H_6\) at \(d=4\).
  The target is in each case the integral of the continuous word.
  There are \(6+10+16+16=48\) such identities.
- Every word of length at most four containing \(B\) kills the
  actual column \(q\) from \(\lambda^{\mathsf T}\), giving 26
  identities. Pure mark moments are separately exact.
- The remaining two checks are the original unary and nested
  squares described below.

## 3. Why all original trees through order ten are paid

Write \(g_t\) for the nominal derivative polynomial, \(h_t\) for
\(g_t-D_9\Phi_{t,F}\), and \(e_t\) for the raw profile error. The
ordinary convention is used for this argument; all statements
are homogeneous under the size normalization used to select
\(\psi_F\). Up through size ten, a root can have at most one
child \(u\) of size at least five. The other children's primitive
product \(p\) is exact on the raw and old contact rows. With
\(z_t=Eh_t+e_t\), the actual recursion is
\[
       z_t=E(h_t-pJh_u)+C_p Bz_u+C_pq\chi(\Phi_{u,F}).
\]
If there is no such child, \(e_t=0\). The applicable old bracket
\(h_t-pJh_u\), or \(h_t\) at the bottom, vanishes at all three
contacts by the original incoming integration and evaluation. Its
degree is at most \(|t|-1\). Moreover \(h_t=0\) for \(|t|\le5\)
and at size six its bracket is in the actual \(H_6\), since a
possible fifth child still has \(h_u=0\).

At the output root, old and raw contributions of \(-pJh_u\)
combine into \(-\int_0^1pJh_u\) by the pooled exact scalar
quadrature. Expand the remaining \(Bz_u\) along its unique
large-child path. A word ending in \(B\) on an old bracket of
size \(m\) has length \(d=|t|-m\). For \(m\ge6\), \(d\le4\);
at \(d\le3\) the degree bound gives \(K_3\mathcal P_{6-d}\), and
at \(d=4\) it gives the actual size-six space. Any insertion
of \(q\) from a child of size at least five has word length at
most \(|t|-5-1\le4\). These are precisely the exact equations
listed above. The continuous recursion for the remaining terms
telescopes to \(h_u\), since adding back \(pJh_u\) recovers the
original bracket's \(h_t\). Thus the output cancels
\(-\int_0^1pJh_u\) exactly. If there is no large child at the
output, pure scalar quadrature suffices. This proves the
original elementary weights through size ten; it does not infer
equality from interval residuals.

## 4. Actual squares, distinctness and strict order-eleven failure

Take \(s_F=A_F\psi_F\). The actual incoming vector of the physical
center \(\psi=(\psi_F,0)\) is \((s_F,q)\), with \(s_F=0\) at all
three old contact rows. The original square and first leaf mark
are therefore paid by the two scalar squares. Put \(P=D_9(s_F^2)\);
the three old values of \(P\) are zero by literal evaluation.
The unary parent of the square is paid because
\[
                  W(q^2-E P)=-\int_0^1 JP.
\]
The nested square with children \([\psi]\) and \(\psi\) uses the
actual read
\[
              (\lambda\odot q)^{\mathsf T}B(q-E D_9s_F)=0 .
\]
The additional raw polynomial term has degree at most five and
is killed by the pure marked \(q\) moments. The additional
centered term is a scalar multiple of \(\lambda^{\mathsf T}q^2\).
No receiving row is silently discarded. In particular the retained
clock-one row has a live last tap of magnitude greater than six.

Independent ordinary root-multiset and normalized leaf-graft
recursions on the algebraic literal enclosure each audit all
**1,205** ordinary weights through size ten and the four centered
squares. The size-eleven tree with four leaf children and one
size-six bush has its ordinary weight minus the target strictly
in \((3.36458834,3.36458836)\cdot10^{-7}\). Both recursions also
independently separate 1,465 size-eleven failures. Thus the
order is exactly ten.

## Replay

With Python 3 and python-flint, from this directory:

    sha256sum -c MANIFEST.sha256
    python3 -B alg.py | cmp - alg.log
    python3 -B exact.py | cmp - exact.log
    python3 -B trees10.py | cmp - trees10.log

Set RK_RESEARCH_DIR to the repository's research directory if
replaying elsewhere. The order-eight packet and its exact head
are pinned dependencies. The exact row solve regenerates the
literal algebraic JSON (packed coefficients in ascending powers
of \(r\), each a head-field polynomial) and compares it to
\(\texttt{literal.json.gz}\). The last command needs no row solve.
No Lean verification is claimed.
