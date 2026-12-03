# Eighth rank nine with a full first-seed band: initial fifth-fit ingress

Let an original strictly explicit 25-stage tableau have ordinary
rooted order sixteen over a field with \(16!\ne0\).
Write \(F_j,E_j,f_j\) in rooted grade \(j\) (size minus one),
\(c=A\mathbf1,\ y=1-c,\ C=\operatorname{diag}(c)\), and
\(N=A^{\mathsf T}\). Assume
\[
             f_8=9,\qquad \sigma=Nb-yb\ne0,\qquad
                       \#\{y_i:\sigma_i\ne0\}\ge8 .
\]
Use this **first** reflected seed, not the quadratic seed,
to define physical seed sites. The genuine fifth fit
\[
                       \sigma w=\sigma Q(y),\qquad bw=\sigma P(y)
                       \quad(w\in F_5)
\]
has degree bounds \((5,4)\) and rank one or two. Rank one
requires \((f_5,f_6,f_7)=(5,7,8)\). In rank two there is an
actual degree-at-most-\((4,3)\) base pair and its literal
\(Y\)-multiple. Rank zero is impossible over every paid field.
This is not an exclusion of positive ranks or of the one-
or two-label first-seed branches.

## 1. From the full band to a first-seed unweighted cubic port

The [rank-nine backward census](../erk16-width25-eighth-nine-backward-census/README.md)
gives the full original \(E_8^\perp=L_6=\sigma K[Y]_{\le6}(y)\).
For each \(w\in F_5\), the physically weighted rows
\(\sigma w,y\sigma w,bw,ybw,y^2bw\) annihilate \(E_8\).
The first-seed costs are \(5+8+2=15\) before the optional
clock mark, and the ordinary weights have costs at most
\(5+8+2+1=16\). Their fits first have degrees at most six.
With at least eight distinct seed labels, adjacent clock
fits can be compared in degree at most seven. One clock
comparison for \(\sigma w\) refunds its degree to five.
For \(bw\), compare consecutive fits twice, first to
identify each shifted polynomial, then to refund to four.
This earns the displayed pair \(Q,P\).

For any polynomial pair satisfying \(bQ(y)=\sigma P(y)\)
on the seed sites, define its actual contrast
\(V=bQ(y)-\sigma P(y)\). On its support,
\(\sigma_i=0,\ b_i Q(y_i)\ne0\); unlike the quadratic-seed
contrast, \(y_i=0\) is allowed here. The true stopped port is
\[
                 (N(R(y)V))_i=b_i\,J(RQ)(y_i)
       \quad(\sigma_i=0,\ \deg(RQ)\le6,\ \deg(RP)\le5),         \tag{1}
\]
where \(J\) integrates from zero in the reflected coordinate.
Indeed the original degree-\(\le6\) monomial primitive
discrepancy lies in \(L_6=E_8^\perp\).
Also \(N(\sigma RP)\) annihilates \(E_8\) by transferring
one advance and a degree-five multiplier to the paid
first-seed test, \(8+1+5+2=16\).
Both errors vanish at a zero first-seed site.
Similarly the original scalar moment on \(V\) equals
\(\int_0^1 QR\) if \(\deg Q+\deg R\le15\) and
\(\deg P+\deg R\le14\).

A nonzero pair of degrees at most \((3,2)\) is impossible.
If its contrast has at most four numerical labels, the
hull times \(Q\) has degree at most seven; testing that
hull against seven successive powers and the constant
would contradict the paid unweighted Cauchy Gram.
So it has at least five numerical labels, at least four
nonzero. Choose the true last nonzero contrast label \(a\)
and the latest different nonzero label \(b\) in physical
chronology. Every later physical support row after the
first receiver has label zero; after the second receiver
the only possible later support labels are zero and \(a\).
Thus (1) with \(Y,Y^2,Y^3\) at \(a\), and
\(Y(Y-a),Y^2(Y-a)\) at \(b\), gives the familiar two-stop
weighted cubic gate in the
[paid reverse primitive packet](../erk16-paid-physical-weak-ingress/README.md#4-the-cubic-gate-and-the-remaining-forward-replacements).
The multipliers kill all relevant zero-label rows as well
as all repeated \(a\)'s. Each has degree at most three,
so the two caps in (1) are paid. The cubic pair is impossible.

Compare each actual \(Y\)-mark in \(F_{j+1}\) for \(j=4,3\)
to refund the fifth fits to degrees \((j,j-1)\) on \(F_j\).
The cubic gate now gives \(F_3\subseteq H\), where \(H\)
is the literal axis space on
\(G=\{i\ne o:\sigma_i=b_i=0\}\) and \(o\) is the physical
origin. The general \(F_5\) fit kernel is \(F_5\cap H\):
zero \(Q\) forces zero \(P\) on the seed labels, and
the pure origin anchor and the pointwise fits remove
every other coordinate. In particular a fit is determined
by its first polynomial, and \(h=\dim H\ge f_3\ge2\).

## 2. Zero fit would give too few joint primitive directions

The full signed band puts every \(e_g,\ g\in G\), in \(E_8\).
Its origin and ordinary weighted clock probes vanish,
so its scalar model in \(E_8=F_8+K[X]_{\le8}(c)\) is
zero by the anchored Cauchy test through degree seven.
Thus \(H\subseteq F_8\), literally, with no compensation.
It is clock-invariant.

If the fifth fit were zero, \(F_5\subseteq H\).
The [paid outgoing Hermite gain](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean)
gives \(\dim(F_7\cap H)\ge7\): first \(F_5\) cannot be
invariant since \(f_5\ge5\) and \(f_6\le7\), so
\(V_6=F_5+CF_5\subseteq F_6\cap H\) has dimension at
least six. If that dimension is six, \(V_6\) cannot
be invariant either, since \(f_7\le8\); then
\(V_6+CV_6\) supplies the seventh dimension.
Writing \(\Pi\) for restriction off \(G\), the actual
unary grade law now gives
\[
                \dim\Pi(F_8+AH)\le 9-h+h-7=2.
\]
The true nonblind positions include the origin and all
first-seed sites, hence at least four different
nonorigin labels. Apply the
[four-first-occurrence confluent proof](../erk16-width25-zero-fifth-four-literal-receivers/README.md):
a single blind restriction supplies all four masked
actual reads, the degree-seven primitive corrections
are in \(F_8\), and the admitted primitives have rank
four by their four double plus one simple roots.
This contradicts the two-dimensional image cap.

## 3. The positive fit has a common ratio and at most two dimensions

Let \(m=|\operatorname{supp}\sigma|\) and \(n\) its numerical
label count. Then \(m\ge16\): if \(n\ge16\) this is direct;
if \(8\le n\le15\), the paid degree-fourteen seed powers
give zero pool and at least two actual seed rows per
label. The cross product of any two fifth pairs has
degree at most nine and vanishes at all seed labels.
It is an identity for \(n\ge10\).

For \(n=8,9\), at least eight numerical ordinary \(b\)-pools
are nonzero, by the unweighted Cauchy test on a hull of
degree at most seven. At most \(25-m-h\) of them have
a nonzero off-seed \(b\) contribution. At each remaining
nonzero seed-only pool, the signed seed pool is zero, so
the pointwise seed relation gives first \(Q=0\), then \(P=0\)
at this label. The cross products have at least \(m+h-17\)
such double roots. Except at \(n=8,m=16,h=2\), this makes
at least ten roots counted with multiplicity and proves
the identity. In the exceptional count the fit rank is
at least \(f_5-h\ge3\). Kill the highest allowed coefficient
of each polynomial to select a nonzero pair of degrees
at most \((4,3)\). Its cross product with any pair now
has degree at most eight and at least nine roots with
multiplicity. A single such nonzero pair fixes a common
ratio for all fits.

As usual all pairs are polynomial multiples of a fixed
coprime pair (use \((1,0)\) if the partners vanish).
Rank at least three would kill the two highest multiplier
coefficients and produce the forbidden \((3,2)\) pair.
For rank two divide the common gcd of two independent
multipliers. The divided pair still satisfies the seed
relation at every actual row because the remaining
multipliers are coprime. If their highest degree were
at least two, the divided pair would have degrees at
most \((3,2)\). Thus the remaining multipliers span
all affine polynomials, giving the actual two fits
asserted in the statement.

Finally at a single fifth step, \(F_6=F_5+CF_5\) by the
paid outgoing gain. A positive seed trace grows by one
(the separated highest degree advances), and its
compensated or physical kernel is here exactly the
literal \(F_6\cap H\): all live off-seed reads vanish
on this actual clock span. Hence the kernel equals
\(F_5\cap H\), is invariant, and its outgoing gain gives
\(f_5-r+3\le f_6\), so \(r\ge2\).
Strict growth and \(f_8=9\) leave rank one only at
\((f_5,f_6,f_7)=(5,7,8)\).
The physical disjoint count is \(m+h+|\operatorname{supp}V|\le25\);
in this first-seed chart no additional separate terminal
slot is assumed.
