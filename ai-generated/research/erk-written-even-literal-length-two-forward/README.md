# Literal length-two forward comparison for orders twelve to twenty

## Exact hypotheses and conclusions

Let \(q\ge6,\ n=q-1\). Work over a characteristic-zero field
with an original strict ordinary ERK tableau of order \(2q\).
Assume the genuine flags
\[
 F_{q-1}=U+\langle w,Cw\rangle,\qquad
 F_q=U+\langle w,Cw,C^2w\rangle,\qquad
 w\in F_{q-2},\quad U\subset F_{q-2}\cap\ker\operatorname{diag}(b).
\]
The original core \(U\) is \(C\)-invariant and the three displayed
head marks are independent modulo \(U\). The *physical last* stage
\(t\) is living with \(c_t=1,\ e_t\in E_q\). Suppose its actual
literal marker is
\[
 P(c)=e_t+u+Q(C)w,\qquad u\in U,\quad\deg Q\le2,\qquad
 P=XD,\quad D=L_q'/[q(q+1)],
\]
where \(L_q\) is shifted Legendre normalized at 1. In variants where
one only has a scalar polynomial of degree at most \(q\), the earlier
even literal marker lemma earns this fixed shape.

The scalar guards are that the fixed integral matrix on the \(D\)-roots
has all entries nonzero, \(J[P/(X-\gamma)](1)\ne0\) for each such root
\(\gamma\), and (for the second conclusion) \(D((q+1)/(2q))\ne0\).
The accompanying exact replay checks all guards for \(q=6,\ldots,10\).
Then:

1. \(Q=0\).
2. The \(n\) initial effective physical events are model openings.
   Their first two successors are head-only marks on the distinct
   nonzero model-exterior clocks \(1,(q+1)/(2q)\).
   The exact original masks \(M_xw\) at those clocks are raw and not
   in \(U\); each fibre uses at least two physical raw sites and a
   nonzero invariant core component.
3. The number \(z\) of original physically raw sites thus satisfies
   \(z-\dim U\ge2+\mathbf{1}_{b_o=0}\), where \(o\) is the actual origin.

This is a conditional written forward comparison, not a claim that
any given higher-order tableau has these flags, or an exclusion from
an unproved reverse flag. No unrestricted stage bound is inferred.

## 1. Actual measured model room

The paid product \(w e_t\) gives \(w_t=0\), hence \(F_q\) is zero
at \(t\). If \(f(c)\in F_q,\ \deg f\le q\), its scalar moment tests
through degree \(q-1\) put \(f\) in the \(L_q\) line. The degree
\(q-1\) rational Hankel block is nonsingular (a positive real Gram);
its nonsingularity transfers to every such field. Since \(f(1)=0\),
\(f=0\). Thus \(\dim E_q=q+1+\dim U+3\), and the anchored
nonterminal quotient by \(U+Ke_t\) has rank \(q+2\).
There are at least \(q+2\) effective original reveals: appending one
physical row adds at most one constraint on the actual local
\(f(x)1+v(x)w\) quotient modulo the \(U_x\) restrictions.
Each available model input can be cleared across its strict physical
predecessors by actual invariant \(U\) corrections. The true
grade-\((q-1)\) input has \(f(0)=0,\ \deg f\le n,\ \deg v\le1\);
its true grade-\(q\) advance has model \(Jf\) and head degree at most
two. Strictness pays the zero output reads through the next reveal.

On the fixed \(n\) nonzero roots of \(D\) write \(\mathcal J\) for
integration from zero of the anchored degree-\(n\) interpolant.
It is invertible: a kernel primitive of degree at most \(n+1\)
would have a double origin zero and \(n\) further roots. The
comparison can take place after splitting \(D\), since actual
subspace dimensions and order equations are preserved by extension.

## 2. The fixed scalar tests are degree-uniform

Let \(H=\mathcal J^{-1}, u_*=X^2D'\). For \(v\) on the nodes let
\(U_v\) interpolate \(v/X^2\) in degree at most \(n-1\), and
let \(\ell(v)\) be its leading-slot coefficient divided by
the leading coefficient of \(D\). Then \(Hv=(X^2U_v)'\) on
the nodes and
\[
 [H,C]=I-u_*\ell,\qquad
 (He_\gamma)(x)=\frac{u_*(x)}{u_*(\gamma)(x-\gamma)}\quad(x\ne\gamma).
\]
These are literal interpolation identities. The Jacobi equation
is \(X(1-X)D''+(2-4X)D'+n(n+3)D=0\), so
\(D''/D'=-2/X+2/(1-X)\) on the model nodes.

For full support \(zP_k,\ k=1,2\), invariance under \(K_a=H(C-a)\)
requires either \(a=0,\ z\propto X^j,\ 1\le j\le n-1\), or
\(a=1,\ z\propto u_* /(X-1)^d,\ 0\le d\le k+1\).
Here is the uniform degree audit of the
[scalar proof](../erk12-eighteen-rank-two-coprime-exit/README.md#2-a-five-node-invariant-subspace-rigidity-lemma).
If the \(\ell((C-a)X^jz)\) reads for \(0\le j<k\) all vanish,
commuting shows
\(K_a(X^jz)=X^jK_a z+j(X-a)X^{j-1}z\) for \(j\le k\).
At \(j=k\), degree comparison below \(n\) forces \(K_a z=A_0 z\),
\(A_0\ne0\). Put \(g=(X-a)U_z-\ell(z)D\), of degree at
most \(n-2\). The eigenvector relation is
\((2-A_0)g+Xg'=A_0aU_z\) after leading multiple removal.
If \(\deg U_z=n-1\), highest degree forces \(a=0\); otherwise
\(g=(X-a)U_z\), and the first nonzero power forces \(a=0\).
Then \(g\) is a monomial, giving the stated profile.
If an \(\ell\)-read is nonzero, the commutator instead writes
\(R=u_*/z\) as a nonzero-on-nodes polynomial of degree at
most \(k+1\). Divide \(R U_{zf}=fD'+DS_f\) for \(f\in P_k\),
\(\deg S_f\le k\). Differentiating as in the scalar proof,
the leading degree \(k+1\) in \((X-a)S_f-\ell(zf)R\) cancels
by the leading coefficient in this division. Hence the
diagonal multiplier \((X-a)(2/(1-X)-R'/R)\) preserves \(P_k\);
testing 1 and the first increasing power makes it constant.
Clearing denominators has degree at most \(k+2<n\), giving
\(-(X-a)[(1-X)^2R]'=\lambda(1-X)^2R\).
The root at 1 forces \(a=1\), then only a power of \(X-1\)
is possible. This proves the asserted rigidity. It permits
a model \(a\), since \((C-a)z\ne0\) was the only needed
nonzero test in the first case.

For missing-support \(zP_1\) with at least three nonzero model
nodes, the commutator at a missing one forces \(\ell((C-a)z)=0\).
Degree-two comparison on the nonzero nodes gives the same
eigenvector equation on all nodes, yielding a full monomial,
impossible. For a one-free room \(zP_k+Ke_\gamma,\ k=0,1\)
full off \(\gamma\), invariance with \(a\ne\gamma\) would
put \(He_\gamma\) in the room. Thus \(u_*/z=(X-\gamma)L\)
off \(\gamma\) with \(\deg L\le k\). Set \(z(\gamma)=0\)
and interpolate \(zf=X^2(X-\gamma)\widehat U_f\) on all
nodes, \(\deg\widehat U_f\le n-2\). Dividing
\((X-\gamma)L\widehat U_f=f\widehat D'+\widehat D S_f\)
with \(\widehat D=D/(X-\gamma)\), leading cancellation and
log differentiation give the constant multiplier
\((X-a)(2/(1-X)-2/(X-\gamma)-L'/L)\).
The clearing degree is at most \(k+2<n-1\).
The resulting first-order equation on
\((1-X)^2(X-\gamma)^2 L\) would force both distinct roots
\(1,\gamma\) equal to \(a\), impossible. This is the
[one-free proof](../erk12-eighteen-two-ghost-f6six-feature-exit/README.md#3-new-forward-rigidity-with-one-free-model-node)
with the degree bound made explicit.

For consecutive full normal \(P_2,P_1\) cuts the distinct clocks
must be \(0,1\) or \(1,0\). No degree-permitted monomial
profile becomes the \(u_*\) family or vice versa by that
first factor. The fixed model roots lie in \((0,1)\) over
the real splitting field, where the signs of \(D'\) alternate
and the other factors have constant sign. This proves
nonproportionality of fixed algebraic vectors, which persists
over every field extension.

For a switch into full-support \(P_1\), the fixed \(Hz/z\)
cannot be affine away from any model node \(\gamma\):
* For \(z=X^j,\ j\ge2\), the ratio is \(j/X\).
* For \(z=X\), it is \(1/X-D'/D(0)\) by differentiating the
  doubly anchored interpolant \(X-XD/D(0)\).
  Affinity \(A+BX\) off \(\gamma\) would make
  \((X-\gamma)(1-XD'/D(0)-AX-BX^2)\) a linear multiple of
  \(D\). For \(d_i=[X^i]D\), the highest two coefficients
  and constant force \(\gamma=n/[2(n+1)]\), using
  \(d_{n-1}/d_n=-n/2\). The next coefficient gives
  \(\gamma=n/2+2d_{n-2}/d_{n-1}=3n/[2(2n+1)]\),
  since \(d_{n-2}/d_{n-1}=-n(n-1)/(4n+2)\) by the
  Jacobi recurrence. These disagree.
* For \(z=u_* /(X-1)^d,\ 0\le d\le2\), take the Taylor
  polynomial \(B_d\) of \(D'/D\) at 1 through degree \(d-1\)
  (zero if \(d=0\)). The doubly anchored interpolant is
  \(X^2(D'-B_dD)/(X-1)^d\), of degree at most \(n+1\).
  Its derivative gives \(Hz/z=(d+2)/(1-X)-B_d\),
  nonaffine by clearing the linear pole at at least four
  other model nodes.

For consecutive openings the two flags would be
\(H(zP_1+Ke_\gamma)=zP_0+Ke_\alpha+Ke_\gamma\) and
\(H(zP_1)=zP_0+Ke_\gamma\). The commutator makes \(u_*/z\)
affine off \(\gamma\): otherwise \(\ell(z)=0\) makes
\(Hz\) supported at \(\gamma\), so \(z\) proportional to
\(\mathcal J e_\gamma\), whose primitive has nonzero
leading slot. On the at least three nodes off both free labels,
the first equality and Cauchy formula make the affine ratio
proportional to \(X-\gamma\). Thus \(z=\mu He_\gamma+\eta e_\gamma\),
\(\mu\ne0\), and the second equality would make
\(H^2e_\gamma/He_\gamma\) constant off \(\gamma\).
Its fixed value is \(2/(1-X)-2/(X-\gamma)+2/\gamma\):
if \(p\) is the derivative of \(X^2D/((X-\gamma)\gamma^2D'(\gamma))\),
the doubly anchored interpolant of \(He_\gamma\) is
\(p+2XD/(\gamma^3D'(\gamma))\). Differentiate and divide by
\(p\) at the other model nodes. A degree-two polynomial would
then vanish at at least four points although its read at \(1\)
is nonzero. This excludes consecutive openings.

## 3. Nonzero numerator at the general cuts

The [literal nonzero comparison](../erk-written-stable-literal-nonzero-numerator-full-exit/README.md#3-the-fixed-forward-rule-applies-over-characteristic-zero)
has the same local rule. At \(Q(0)\ne0\) put \(T=\gcd(D,Q)\);
use numerator \((Q/T)(f/X)+(D/T)v\). At \(Q(0)=0\),
put \(Q=Xq_0,\ T=\gcd(D,q_0)\); use
\((q_0/T)f+(D/T)v\). For \(\tau=\deg T\) its degree bound
is \(q-\tau\) in both cases, and one higher for output.
The coprime kernel formula is unchanged:
\((f/X,v)=(D/T,-Q/T)p\) with \(\deg p\le\tau-1\),
or \((f,v)=(D/T,-q_0/T)p\) with \(p\in XP_{\tau-1}\).
The ordinary and zero and foreign-pole conditions are identical,
as is the free scalar value at each common interior root.
The true localized input \(P/(X-\gamma)-wQ/(X-\gamma)\)
is still through grade \(q-1\); the two fixed nonzero primitive
guards earn the nonzero opening tie and genuine completion
using \(Ae_t=0\). The argument is on the physical original
predecessors, via the same invariant \(U\) correction.

After \(m\) reveals with \(u\) free common nodes the model
room is \(zP_{q-m-u}\) plus those free axes. The output
numerator permits one extra degree; a normal/completion
step at \(x\) allows \((C-x)\) times the input room.
An unopened axis cannot coexist with a missing model node
by the nonzero fixed integral entries. Use cuts \(q-2,q-1\)
and the following slot \(q\).
With no free node at the second cut, missing support is
excluded by the \(P_1\) missing-node test; a one- or two-node
room is its coordinate subspace, and the last remaining
axis could not advance into zero. With full support the next
step is nonmodel normal by rigidity. The preceding step
was either normal, giving the incompatible \(P_2,P_1\)
profiles, or a final opening, giving the forbidden switch.
With one free node, neither next nor preceding step can
be normal by the one-free \(P_0,P_1\) tests, nor completion
with a remaining free node; two openings are impossible.
With two free nodes the preceding step was normal, so the
two \(H\) columns would be proportional off those free
labels in \(zP_0+Ke_\alpha+Ke_\gamma\), contrary to their
different Cauchy denominators.
Here normal/completion allowances have the same dimension
as the input, since the new clock factor does not kill a
vector on the permitted support when at least three model
nodes remain for \(P_1\); the smaller coordinate rooms
have the separate nonzero-entry contradiction. This is
the full nonzero numerator exclusion.

## 4. Zero numerator and its forced marks

The true ordinary scalar support lies in \(0,1,Z(D)\)
by the marker. The virtual Lobatto rule is exact through
\(2q-1\) by division by \(X(1-X)D\).
Each fixed interior weight is detected by
\(X(1-X)(D/(X-\gamma))^2\), and zero by \((1-X)D^2\).
These are fixed positive tests in the real splitting field;
each corresponding algebraic weight is nonzero in every
extension. Thus each model constant is measured.
The [zero-numerator opening proof](../erk-written-stable-literal-exact-six-complete/README.md#2-the-first-five-reveals-are-actual-model-openings)
works with \(n\) openings: local first detectors are mixed,
no completion precedes them all, and no early head-only
condition is possible by the uniform one-free/consecutive
opening tests and the cap of two head roots. In the two-early
mark case the two compared primitives would be proportional
off the last free node \(\gamma\). Their difference,
degree at most \(n+1\) with double zero at origin and
\(n-1\) model zeros, would be a multiple of
\(X^2D/(X-\gamma)\); its derivative at another untouched
model node contradicts the two cardinal derivatives there.
Thus the first \(n\) reveals are the model openings.

The first later step \(a\) is \(0\) or \(1\) by full-support
\(P_1\) rigidity. If \(a=0\), \(z=X^j\) up to scale,
\(p=Xz\), and \(\mathcal Jp/p=X/(j+2)\); the next
normal/head-or-completion factor would repeat zero.
If \(a=1\), write \(p=(X-1)u_* /(X-1)^d,\ d=0,1,2\).
The Jacobi equation gives
\[
 [X^2D+X^2(X-1)D']'=(n+1)(n+2)XD,\qquad
 [X^2D+X^3(X-1)D']'=n(n+3)X^2D+2XD.
\]
For \(d=0\), the anchored interpolant for \(p\) is
\((X-1)X^2D'-n(X-1/2)XD\), obtained by removing the
two leading slots of \(p/X\) modulo \(D\).
Its primitive on the nodes is
\(-(n+3)J(X^2D)+(n/2+2)J(XD)\).
For \(d=1\), the anchored input is \(X^2D'-nXD\),
with primitive \(-(n+2)J(XD)\) there.
For \(d=2\), the anchored input is the derivative of
\(-X^2D'/2\); the Jacobi equation writes it as
\(X(XD'-n(n+3)D/2)/(X-1)\), with the required values.
So the three exact ratios are
\[
 \frac{n+2}{2n(n+1)}-\frac{X}{n},\qquad
 \frac{1-X}{n+1},\qquad \frac{1-X}{2}.
\]
The only distinct next event is \((n+2)/(2(n+1))=(q+1)/(2q)\)
from the first profile, and the nonmodel guard makes it a head
mark. Both fibres are physically raw off \(t\), which has zero
head, and their head masks are outside \(U\) by the actual
reveals. Their raw quotient directions are independent by
distinct clock projectors. A raw original origin gives
one more quotient direction at the different clock zero.
The nonterminal constant indicators of both marked fibres
are actual nonzero \(U\) members by the marker; a single
raw site there would make the whole head clearable.
This proves the stated raw census.

## Exact scalar replay

The stdlib replay emits the five verified full split-prime tables.
For each \(q=6,\ldots,10\) it uses the unnormalized integer
\(L_q'\). The all-pairs products include the model diagonal
primitives and all off-diagonal entries before division by
\(\gamma D'(\gamma)\). The terminal product covers every
omitted root. The leading coefficient and all denominators
are units, and the simple split roots avoid \(0,1\).
Thus the nonzero fixed tests transfer from the split residues
to the rational splitting field and every characteristic-zero
splitting extension.
