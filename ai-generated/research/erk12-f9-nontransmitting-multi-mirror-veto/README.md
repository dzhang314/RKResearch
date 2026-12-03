# Several nontransmitting rough mirrors cannot complete this real F9 head to order twelve

This excludes order twelve for the stipulated 19-stage family with
\(k=2,3,4\) distinct nonunit, nontransmitting old mirrors and
\(b=10-k\) distinct off-contact clean rows. The literal old head has
three distinct rough noncontact clocks, so its genuinely all-rough
cases have \(k=2,3\). The arithmetic in the proof also allows
\(k=4\) when the mirrors include other eligible distinct old
clocks. The result does not exclude a single mirror, a mirror
receiving at clock one, transmitting mirrors, or general 19-stage
tableaux. There is an
[exact two-mirror control of order nine](../erk12-f9-two-rough-mirrors-nine).

## 1. The actual setup

Use the nine-row old head and dense-five decoder from the
[paid rough mirror construction](../erk12-f9-paid-rough-mirror-nine).
There are three exact old incoming integration and evaluation
contacts \(0,1,\sigma\). Write \(K_3=X(X-1)(X-\sigma)\).
The actual sources \(h_t=g_t-D_9\Phi_{t,F}\) from old rooted
trees with all children of size at most four span
\(K_3\mathcal P_{n-4}\) through each size \(n=7,\dots,11\).
At size six the full actual source space \(H_6\) has dimension
two and consists of polynomials of degree at most five
vanishing at all old contacts. These are exact head facts,
and the replay rechecks the ranks \(2,4,5,6,7,8\).

Use \(b=10-k\) clean raw rows, strictly chronological amongst
themselves, with distinct off-contact real clocks \(X_i\),
strict block \(B\), and old attachment \((I_X-BE)D_9\).
No other row uses any mirror. The \(i\)-th mirror has the same
clock \(r_i\) as its chosen old row, with \(r_i\ne1\), all
\(r_i\) distinct. Its incoming row is the actual old row
perturbed by clean taps \(R_i\) and compensator \(-R_iED_9\).
The chosen old weight and mirror weight are opposite;
the only remaining old ordinary masses are at the three
contacts. Write \(\nu_i\) for the mirror weight times \(R_i\).
The raw chronology can interleave mirrors, provided these
causal and nontransmitting hypotheses hold. Signed and
vanishing clean masses, and exterior clocks, are allowed.

As before \(z_t=Eh_t+e_t\) on clean rows. The original mirror
primitive difference on a child \(t\) is \(R_i z_t\).
It is zero when \(|t|\le5\). Through order twelve there
can be only one child of size at least six at a root.
In particular for roots with only leaf siblings of the
large child, the actual original reduced order equations
are exactly
\[
 M_j z_t=\int_0^1 T^jJ h_t\,dX,\qquad
 M_j=\lambda^{\mathsf T}T^j B+\Delta_j,\qquad
 \Delta_j=\sum_i(1-r_i)^j \nu_i,\qquad |t|+j+1\le12 ,
                                                               \tag{1}
\]
where \(T=1-X\) is a continuous polynomial or the corresponding
diagonal matrix. The \(T^j\) mark is a combination of actual
leaf counts of at most \(j\); the non-leaf sibling conditions
are not used. The omitted \(-T^jJh_t\) terms are paid by
exact pooled scalar degree eleven, since the true original
scalar bush moments have this degree and the mirror masses
cancel their old partners.

## 2. Actual mirror rows annihilate the low clean sources

For no-large-child trees the clean raw profiles are truthful,
so \(z_t=Eh_t\). The tests \(j=0,\ |t|\le11\) in (1)
therefore force
\[
                        M_0=\lambda^{\mathsf T}T.         \tag{2}
\]
Indeed the canonical row pays \(\int Jf\) on \(K_3\mathcal P_7\)
by exact scalar quadrature, and evaluation of that space is
onto all \(b\le8\) clean coordinates.

Fix \(1\le j\le k\). Apply the true unary output equation
\(M_0 z_v=\int J h_v\) to the original parent \(v\) with
child \(t\) and sibling mark \(T^{j-1}\). This parent denotes
the actual linear combination of roots with up to \(j-1\)
leaf siblings. Its clean recursion is
\[
 z_v=E(h_v-T^{j-1}J h_t)+T^{j-1}B z_t .
\]
The bracket is zero at all three old contacts, and has
degree at most \(|t|+j-1\le10\). The physical (2) therefore
pays its integral against \(J\) by scalar degree eleven.
It follows that
\[
 \lambda^{\mathsf T}T^j Bz_t
     =\int J(T^{j-1}J h_t)=\int T^j J h_t
                      \qquad (|t|\le11-j).
\]
Subtract the original \(j\)-marked output (1).
Thus \(\Delta_j z_t=0\) through size \(11-j\), with no
assumption on rough cubic shape. The \(k\) rows
\(((1-r_i)^j)_i\), \(1\le j\le k\), form a Vandermonde
times live diagonal. So every actual \(\nu_i z_t=0\)
through size \(11-k=b+1\).

Write \(N_b(X)=\prod_{i=1}^b(X-X_i)\) and
\(L_i=1/(K_3(X_i)N_b'(X_i))\), all defined by the guards.
The true no-large-child source span through size \(b+1\)
is \(K_3\mathcal P_{b-3}\), of dimension \(b-2\).
Consequently each \(\nu_i\) is the row \(L_i p(X_i)\)
on the clean coordinates for some affine polynomial \(p\)
(separately for each mirror), by leading interpolation.
If all \(\nu_i=0\), every opposite-weight pair has an
identical non-used mirror that can be removed, producing
a real order-twelve tableau of width at most 17,
contrary to the existing real floor of 19. Equivalently
the obstruction below can be read just for a genuine
chart with at least one nonzero mirror row.

## 3. Physical degree-six contradiction

Fix one nonzero \(\nu=L p\). The genuine marked parents
of the actual size-six profiles show
\[
            \nu T^j B E h=0\quad
              (h\in H_6,\quad 0\le j\le b-6).
\]
Indeed their sizes are \(7+j\le b+1\); the original
contact-zero bracket in each is paid by the same
annihilating \(\nu E(K_3\mathcal P_{b-3})=0\).
Hence the interpolation on the \(b\) clean nodes of
\(p(X_i)(BEh)_i/K_3(X_i)\) has degree at most four:
there are \(b-5\) leading-residue equations. Here \(b\ge6\)
and no division by \(p\) at a possibly zero clock has
yet occurred.

There is a nonzero \(h\in H_6\) with \(BEh\) equal on the
clean mesh to \(K_3 f\) for a polynomial \(f\) of degree
at most three.

- If \(p\) is a nonzero constant, both directions first
  give \(K_3\mathcal P_4\); take a nonzero combination
  killing the single extra leading coefficient.
- If \(p\) is linear and its root is off the mesh, take a
  nonzero combination killing the value of the degree-four
  numerator at that root. Then division by \(p\) gives
  the claimed polynomial on all nodes.
- If the root is on the mesh, the numerator vanishes
  there automatically. Divide it as a polynomial. Its
  quotient gives the claimed shape except for at most
  one physical atom. Kill that atom by a nonzero linear
  combination of the two directions.

For this nonzero \(h\), all literal \(\nu_i E h=0\)
and \(z_t=Eh_t\) for size-six inputs. The original
(1) for \(h\) now gives for \(j=0,\dots,5\)
\[
                  \int T^j(K_3f-Jh)=0 .
\]
This uses exact scalar degree eleven and the vanishing
of \(K_3 f\) at all old contacts. The difference has
degree at most six and is zero at zero. Testing with
\((K_3 f-Jh)/X\), of degree at most five, gives a
nonnegative integral of \(X\) times a square, hence
\(K_3 f=Jh\) as polynomials. Since also \(h=0\) at
the three contacts, \(Jh\) has a double zero at each
and is a nonzero multiple of \(K_3^2\). But the first
strict clean row gives \((BEh)_1=0\) and its actual
clock is off all contacts, where \(Jh\ne0\).
This contradiction covers the indicated family.

## Replay

With Python 3 and python-flint:

    sha256sum -c MANIFEST.sha256
    python3 -B replay.py | cmp - replay.log

Set RK_RESEARCH_DIR for the canonical research directory
when needed. The replay checks the original head ranks and
degree/primitive ingredients. The universal chronology,
Vandermonde and positivity arguments are given above.
No Lean verification is claimed.
