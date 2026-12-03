# A symmetric two-retained-contact obstruction for the actual centered-fifth tableau

This excludes ordinary order eleven in the guarded real centered-fifth
layout below with an antisymmetric contrast on eight early paired
donors. It also excludes order twelve with an arbitrary nonzero
contrast supported on the same eight donors, since order twelve itself
forces that antisymmetry. The proof uses original tree conditions, not
an assumption prescribing the first adjoint or an overdetermined
sufficient system. This is not a general 19-stage exclusion.

## 1. Literal layout and actual source span

Take the nine physical rows, \(D_9,\chi,\psi_F\), and the larger-branch
\(0,1,\sigma\) contacts from the
[pinned centered-fifth head and control](../erk12-f9-centered-fifth-retained-endpoint-eight).
In particular \(0.31<\sigma<0.32\). Old output weights are supported on
these three contacts. Append ten raw stages with actual attachment
\[
       (I_X-BE)D_9+q\chi
\]
and arbitrary strict raw \(B\), where \(E\) is the indicated raw point
evaluation and \(I_X=EJ\) is integration from zero to those points.
The first eight raw clocks are exactly the four reflected pairs
\(1/2\pm\sqrt{y_i}\), where the \(y_i\) are distinct positive real
numbers, none \(d=1/4\). Each pair has equal, individually nonzero
ordinary raw masses \(\lambda\). Their chronology is arbitrary.
The last two raw rows, denoted \(v,w\), are retained receivers
at \(\sigma,1\), with \(q_v=q_w=0\). In particular no equality
of their incoming rows to the old contact rows is assumed.
There may or may not be an early pair containing \(\sigma\);
exterior abscissae and signed masses are allowed.
Assume \(q\ne0\), and for the order-eleven statement assume it is
antisymmetric on each early pair. No live assumption on
\(\lambda_v,\lambda_w\) is needed.

Write \(K_3=X(X-1)(X-\sigma)\). Use ordinary profiles for
the proof; scaling each tree to the size-normalized convention
does not change an inferred span or equality. For a tree \(t\),
let \(g_t\) be its nominal derivative polynomial and set
\(h_t=g_t-D_9\Phi_{t,F}\). For any tree whose children have size
at most four, all raw profiles are exactly nominal, so its true
raw source \(z_t\) is \(Eh_t\). The original old contact rows
imply \(K_3\mid h_t\) in that case. The genuine old \(h_t\) from
these trees through size eight span \(K_3\mathcal P_4\).
The exact replay obtains ranks \(2,4,5\) cumulatively at sizes
six, seven and eight by two separate tree recursions; dimension
five is also the upper bound since \(\deg h_t\le7\).
No modeled shell rank is used.

The actual center \(\psi=(\psi_F,0)\) has incoming vector
\(A\psi=(s_F,q)\), with \(s_F=A_F\psi_F\), zero on the old
contact rows. The original marked profiles \(C^j A\psi\)
have size \(6+j\) (where the old components use their own
clocks). The nominal polynomial of each centered combination
is zero, and its old source has degree at most four and
vanishes at the three old contacts. Thus for \(j=0,1,2\)
these original profiles have raw source \(E h+C^jq\)
with \(h\in K_3\mathcal P_1\).

## 2. Exact symmetric scalar rank

Assume the required ordinary conditions. The original scalar
bush weights give the degree-ten scalar rule. The odd first and
third moments about \(1/2\) show that the total mass at the
two endpoints is split equally and that the *extra* mass at
\(\sigma\), apart from its possible paired donor mass, is zero:
the two equations have nonzero determinant because
\(\sigma-1/2\notin\{0,\pm1/2\}\).
This argument also applies when there is no paired donor at
\(\sigma\). Hence the symmetric scalar rule has exactly the
five squared sites \(d,y_1,\dots,y_4\), and is exact through
degree five in \(Y=(X-1/2)^2\). Put
\[
 Q(Y)=\prod_{i=1}^4(Y-y_i),\qquad
 G_i=\int_0^1 (Y-d)\frac{Q(Y)}{Y-y_i}\,dX .
\]
The shared single raw weight on pair \(i\) is
\(G_i/(2(y_i-d)Q'(y_i))\) by cardinal integration. Thus all \(G_i\)
are nonzero and \(\int_0^1 (Y-d)Q(Y)\,dX=0\).

Actual outputs of \(C^jA\psi\) give
\(\lambda^{\mathsf T}C^j q=0\) up through \(j=5\) at order
eleven and up through \(j=6\) at order twelve.
Antisymmetry gives the sixth moment from the first six at
order eleven, by centering the polynomial at \(1/2\).
On eight distinct nodes these moments mean
\[
       \lambda_i q_i = \kappa/N_8'(X_i),\qquad
       \kappa\ne0,\qquad N_8(X)=Q((X-1/2)^2).
\]
This follows from leading polynomial interpolation and the
seven independent moment equations. It also proves the
antisymmetry in the order-twelve case without imposing it.
The actual square of \(A\psi\), a centered combination of
size-eleven trees, gives \(\sum\lambda_iq_i^2=0\); all its old
weighted square terms vanish. Its first mark also vanishes
by symmetry.

Let \(F(Y)\) interpolate, to degree at most three, the values
\[
              F(y_i)=\frac{y_i-d}{y_i G_i}.
\]
Each individual raw value \(\lambda_iq_i^2\) in that pair is
\(\kappa^2 F(y_i)/(2Q'(y_i))\). The square condition kills the
cubic leading coefficient of \(F\). The true four-cardinal rule
for the positive continuous measure \((d-Y)dX\) has masses
\(-G_i/Q'(y_i)\) and is exact through degree four (the last
degree uses the displayed nodal moment). For \(j=0,1\) this gives
\[
 \int_0^1 (d-Y)Y^{j+1}F(Y)\,dX
    =-\sum_i \frac{y_i^j(y_i-d)}{Q'(y_i)}=0.
\]
The final sum is zero by leading interpolation. Positivity
of \((d-Y)YdX\) on the continuous interval makes the
nonzero \(F\) a scalar multiple of
\[
                 P_2(Y)=Y^2-\frac5{22}Y+\frac5{528}.
\]
The replay checks the two orthogonality moments,
\(P_2(d)=1/66\), and
\(P_2((\sigma-1/2)^2)\in(0.00269,0.00270)\)
on the exact head branch. Discrete mass positivity has not
been assumed.

On the first eight physical donors the following are a basis:
\[
                E(K_3\mathcal P_4),\qquad q,Cq,C^2q.       \tag{1}
\]
To prove it, set \(m_i=\lambda_iq_i^2\).
If \(\sigma\) is off the early mesh, a dependence of (1) gives
\(q L=E(K_3 f)\) with \(\deg L\le2,\deg f\le4\).
Divide at the eight live \(K_3\) values and read the three
leading residues, with marks \(1,X,X^2\).
Because \(\lambda_iq_i=\kappa/N_8'(X_i)\), the corresponding
matrix on \(L\) is the Hankel matrix of
\(\sum_i m_i X_i^j/K_3(X_i)\) for \(0\le j\le4\).
Its moments equal a sum of evaluations at \(0,1,\sigma\),
with coefficients
\[
    \frac{\Omega(a)}{K_3'(a)},\qquad
    \Omega(a)=\sum_i\frac{m_i}{X_i-a}\qquad(a=0,1,\sigma),
\]
by partial fractions: polynomial quotients of degree at most
one have zero \(m\)-moment. On each symmetric pair, direct
addition and leading interpolation give
\[
      \Omega(a)=-\kappa^2(a-1/2)
         \frac{F((a-1/2)^2)}{Q((a-1/2)^2)} .
\]
All three weights are nonzero by the two Jacobi guards and
the off-mesh hypothesis, so the matrix is an invertible
Vandermonde congruence.

If \(\sigma\) is on the early mesh, \(q_\sigma\ne0\) and the
dependence instead forces \(L=(X-\sigma)L_1\) with
\(\deg L_1\le1\). Divide the remaining seven values by
\(X(X-1)\); their leading residues with marks \(1,X\)
use \(1/N_7'(X_i)=(X_i-\sigma)/N_8'(X_i)\).
Put \(U_j=\sum_i m_i X_i^j/(X_i(X_i-1))\), now summing over
all eight since the factor \(X_i-\sigma\) kills the excluded
term. Symmetry and the two square moments give
\(U_1=U_2=U_3=U_0/2\). Also
\(U_0=\Omega(1)-\Omega(0)\ne0\) by the same endpoint
formula (no value at the on-mesh pole \(\sigma\) is needed).
The two equations on \(L_1\) have determinant
\(-\sigma(1-\sigma)U_0^2/4\ne0\). In both cases \(L=0\)
and \(f=0\) (at least seven live \(K_3\) values).

## 3. The literal second and third adjoints contradict strictness

Write \(C=\operatorname{diag}(X)\) on the raw coordinates,
\(T=1-C\), and denote the last two raw coordinate numbers
by \(v,w\) as above. If a tree \(t\) has raw profile error
\(e_t\), write \(z_t=Eh_t+e_t\). On the original root with
child \(t\) and \(j\) leaves, the actual order condition is
\[
     \lambda^{\mathsf T} C^j B z_t
                =\int_0^1 X^j J h_t\,dX,\qquad |t|+j+1\le11.
                                                               \tag{2}
\]
Indeed the direct \(q\)-term is killed by its pure marked
moments; the old and raw parts of the primitive error
\(-X^j J h_t\) are paid by exact pooled scalar quadrature.
Use \(j=0,1,2\) only.

Let \(W=\lambda^{\mathsf T}B\) and
\(U=\lambda^{\mathsf T}TB\). Subtract \(j=1\) from \(j=0\)
in (2): \(U z_t=\int J^2 h_t\) for all \(|t|\le9\).
In particular the genuine flat sources from §1 give the
reads on \(E(K_3\mathcal P_4)\), and the genuine marked
center gives \(U C^jq=0\) for \(j=0,1,2\), by subtracting
its paid old contact-zero source.

Strictness and \(T_w=0\) mean \(U\) supports only the
first eight donors. Let \(\gamma=\lambda_v(1-\sigma)^2/2\)
and \(e_v^{\mathsf T}\) be the physical coordinate row.
The prescription
\[
                   U=\lambda^{\mathsf T}T^2/2
                                      -\gamma e_v^{\mathsf T}    \tag{3}
\]
has this support and pays all eight reads (1): on the pure
sources the removed atom is at an old contact and pooled
quadrature pays \(\int J^2 h\); on the centered reads it
has zero \(q_v\) and uses only pure marked moments through
degree four. Basis (1) proves that (3) is forced, entirely
independently of the value of \(W\). The same argument
gives \(U E f=\int J^2 f\) for every \(f\in K_3\mathcal P_5\).

For the original unary parent \([t]\), the exact recursion is
\[
 z_{[t]}=E(h_{[t]}-J h_t)+Bz_t+q\chi(\Phi_{t,F}).
\]
For \(|t|\le8\) its first bracket lies in \(K_3\mathcal P_5\)
by the literal old integrations and the degree bound.
Thus the true \(U\) equations on \([t]\) force
\(UB z_t=\int J^3 h_t\).
Use the actual row identity from (3)
\[
           \lambda^{\mathsf T}C^2B
                   =W-2U+2UB+2\gamma B_v .
\]
Fubini gives the identical continuous formula
\(\int X^2 Jh=\int Jh-2\int J^2h+2\int J^3h\).
Consequently \(\gamma B_v z_t=0\) for all \(|t|\le8\).
If \(\lambda_v\ne0\), then \(\gamma\ne0\);
the original flat and marked-center source argument and
basis (1) then give \(B_v=0\). If \(\lambda_v=0\) this
last conclusion is not needed. In either case the eighth
entry of \(U\) is zero by strictness: the only possible
receivers of this donor are \(v\) and \(w\), and their
contributions have just been killed. But (3) gives that
entry as half its live weight times \((1-X_8)^2\ne0\),
where \(X_8\) uses one-based donor numbering.
This contradicts order eleven.

## Replay and scope

With Python 3 and python-flint:

    sha256sum -c MANIFEST.sha256
    python3 -B replay.py | cmp - replay.log

Use RK_RESEARCH_DIR for the canonical research directory when
needed. The replay checks the literal fixed head and exact
arithmetic ingredients; the universal matrix and chronology
arguments are above. This scope does not include general
asymmetric scalar meshes, a ninth \(q\)-bearing stage, or a
different retained-contact chronology.
