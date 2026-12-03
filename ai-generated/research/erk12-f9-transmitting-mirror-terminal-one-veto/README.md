# The one transmitting mirror family is also excluded with a lone final unit clean clock

This excludes order twelve for the stipulated 19-stage F9 family
with one paid rough mirror before the last clean stage, eight
distinct earlier off-contact clean clocks, and final clean clock 1.
All actual compensated outgoing taps are arbitrary.
It includes the [resonant exact order-ten control](../erk12-f9-transmitting-terminal-one-ten),
but is not an exclusion of the general 19-stage problem,
another retained contact, or two clean rows at clock 1.

## Actual physical model and two first covectors

Use the old rows and \(D_9\) from the
[paid rough mirror](../erk12-f9-paid-rough-mirror-nine).
The old true contacts are \(0,1,\sigma\), with
\(K_3=X(X-1)(X-\sigma)\). Let \(B\) be the strict block of
the nine clean stages, \(X_i\) their clocks, and
\(T_i=1-X_i\). The last clean clock \(X_w=1\).
The actual mirror at an original rough clock \(r\) has
clean taps \(R\) and old compensator \(-R E D_9\);
its weight \(-m\) balances weight \(+m\) on the original
rough row, where \(m\ne0\). The other old weights are
at the three contacts. Write \(\nu=-mR\), \(t=1-r\ne0\)
and \(s\) for the actual outgoing compensated clean column.
The added clean input is \(s(\Phi_{\rm mirror}-\Phi_{F,r})\).
Both \(s\) and \(R\) obey the actual mirror chronology.

Let \(d_u\) be the mirror-minus-old profile, \(z_u=Eh_u+e_u\)
the actual clean source, and \(h_u=g_u-D_9\Phi_{u,F}\).
Clean profiles are truthful and \(d_u=0\) through six.
Whenever a root has child \(u\) of size at least six
and leaf mark \(T^j\), its exact reduced ordinary equation is
\[
        M_j z_u + (\lambda^{\mathsf T}T^j s)d_u
                  =\int T^j J h_u,\qquad
        M_j=\lambda^{\mathsf T}T^jB+t^j\nu .
                                                               \tag{1}
\]
This comes from the actual old contact and clean errors
\(-T^jJ h_u\), exact scalar quadrature, and the original
mirror defect. There is at most one such large child
through order twelve. The mark denotes a combination
of genuine leaf counts, not a replacement of other
rough sibling primitives.

For the old no-large-child sources, \(z_u=E h_u\) and
\(d_u=0\). These sources through eleven span
\(K_3\mathcal P_7\), and through ten span \(K_3\mathcal P_6\).
Use leading interpolation on the eight earlier clean
clocks. With \(N_8\) their nodal polynomial,
\(L_i=1/(K_3(X_i)N_8'(X_i))\) there and \(L_w=0\).
The first two genuine rows therefore have the forms
\[
              M_0=\lambda^{\mathsf T}T,\qquad
              M_1=\lambda^{\mathsf T}T^2/2+\delta L .
                                                               \tag{2}
\]
Both rows are zero at the last coordinate for the
actual chronology. No particular \(\delta\) is assumed.

## The noncanonical second row is impossible

Each original rough row has a genuine cubic incoming
discrepancy. Compare the actual output root on an actual
size-six input and three leaves with that on the same
input and one size-three sibling, normalizing their
nominal product to the same cubic. The clean stages have
true small primitives, and the transferred \(d_u\) is zero
on size six. The difference of the two original size-ten
equations forces \(\nu Eh=0\) for every \(h\in H_6\).
Thus \(R E h=0\) also, since \(m\ne0\).
At the parent \(v\) of such an input with mark \(T^k\),
both the old/mirror difference \(d_v\) and the transferred
\(d_u\) vanish. Its actual recursion is
\(z_v=E(h_v-T^kJh)+T^k B E h\). Its contact-zero
bracket has degree at most \(6+k\).

For \(k=0,\dots,3\) the actual outer one-mark output
on \(v\) pays \(M_1\) on the bracket, which is in
\(K_3\mathcal P_6\), and yields
\[
           2M_1 T^k B E h=\int T^{k+2}Jh .
\]
Here \(2\int T J(T^kJh)=\int T^{k+2}Jh\).
The actual direct root with mark \(T^{k+2}\) pays the
same target with \(\lambda^{\mathsf T}T^{k+2}B E h\) by
(1), since \(\nu E h=0\). If \(\delta\ne0\) then
\(L T^k B E h=0\) for all four marks. Hence \(BEh=K_3f\)
on the first eight clean clocks with \(\deg f\le3\)
for every \(h\in H_6\).

Choose a nonzero \(h\in H_6\) with \(Jh(1)=0\).
The direct marked reads \(j=1,\dots,5\) ignore the
possible terminal unit atom and give
\(\int T^j(K_3f-Jh)=0\). The contact-zero numerator
\(K_3f-Jh\) is zero at 0 and 1. Dividing by \(XT\) gives
degree at most four, so these equations test \(XT^2\)
times its square. Positivity gives \(K_3 f=Jh\).
Then \(Jh\) has a double root at every old contact,
so is a nonzero multiple of \(K_3^2\), impossible at
the first strict clean row. Hence \(\delta=0\).

## The canonical second row forces late chronology and fails

Let \(v\) now denote the physical penultimate clean row,
an off-contact clock. The only later clean row has
\(T_w=0\), so the forced \(\delta=0\) implies
\(t\nu_v=\lambda_v T_v^2/2\). If \(\lambda_v\ne0\),
this forces the mirror physically after \(v\). If
\(\lambda_v=0\), both \(\nu_v=0\) and, by \(M_0\),
\(\lambda_w B_{w,v}=0\). With the live last mass the
penultimate row is then an unused zero-output row,
and can be deleted. A dead final mass can also be
deleted. Width at most 18 is impossible by the already
established real floor of 19. Thus the only surviving
chronology is mirror, then final clean, with \(s\)
supported just on the unit clean coordinate.

Consequently \(\lambda^{\mathsf T}T^j s=0\) for \(j\ge1\),
and \(M_1s=0\). Apply the actual one-mark output on
the unary parent of \(u\), \(|u|\le9\). Its bracket is
in the paid contact-zero \(K_3\mathcal P_6\), its internal
transfer is killed by \(M_1s=0\), and its outgoing
transfer is killed by \(\lambda^{\mathsf T}Ts=0\).
This gives \(2M_1Bz_u=\int T^2Jh_u\).
The direct two-mark equation in (1) gives \(M_2z_u\)
equal to the same target. Since \(M_2-2M_1B=t^2\nu\),
the true \(\nu z_u\) vanish through size nine.
If \(\nu=0\), mirror and old row are literally
identical, and eliminating the mirror with its
opposite old correction gives width at most 18 as well.

A nonzero \(\nu\) therefore equals \(Lp\) for a nonzero
affine \(p\), by the actual degree-nine source span
\(K_3\mathcal P_5\). Marked parents of the actual \(H_6\)
inputs give \(\nu T^jBEh=0\) for \(j=0,1,2\); their
contact-zero brackets are already killed and their
transfers vanish. Hence the interpolation
reduced on the eight clean sites of \(p(BEh)/K_3\)
has degree at most four by leading interpolation.
There is a nonzero \(h\in H_6\) with \(BEh=K_3f\) on
the eight sites for \(\deg f\le3\): kill the extra
leading coefficient if \(p\) is constant, the single
polynomial remainder if its root is off the mesh, or
the single physical atom if its root is on the mesh.
In the last case the numerator vanishes at the root
before division, so no zero divisor is silently removed.

The direct \(j=1,\dots,5\) marked reads again give
\(\int T^j(K_3 f-Jh)=0\) without using the terminal
unit atom. Put \(Q=K_3 f-Jh\), of degree at most six
and zero at zero. The \(Q/X\) polynomial is orthogonal
to \(\mathcal P_4\) for positive continuous weight
\(X(1-X)\,dX\), hence a multiple of the monic polynomial
\[
 P_5(X)=(X-\tfrac12)
 \left((X-\tfrac12)^4-\tfrac5{22}(X-\tfrac12)^2+\tfrac5{528}\right).
\]
But the **actual** old primitive ratios give
\(Jh(\sigma)=\mu Jh(1)\), where \(\mu>0.0403\) on
this head. A nonzero \(Q\) multiple of \(XP_5\) instead
has \(Q(\sigma)/Q(1)=\sigma P_5(\sigma)/P_5(1)<-0.0208\).
These statements concern the same ratio since \(K_3 f\)
vanishes at both contacts. The exact arithmetic replay
checks the actual primitive ratio and the signed Jacobi
mismatch. Hence \(Q=0\), and the double roots at the
three contacts once more contradict the first strict
off-contact clean row.

With Python 3 and python-flint:

    sha256sum -c MANIFEST.sha256
    python3 -B replay.py | cmp - replay.log

Set RK_RESEARCH_DIR for the canonical research directory
when needed. No Lean verification is claimed.
