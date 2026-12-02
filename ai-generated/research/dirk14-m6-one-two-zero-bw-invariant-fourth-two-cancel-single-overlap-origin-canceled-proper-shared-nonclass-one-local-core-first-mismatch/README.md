# Real DIRK14 M6 (1,2): shared nonclass one-core block, first detected head mismatch

**Exact scope.** Original real ordinary order-14 DIRK on 19 physical
stages, full \(E_{11}\), actual M6 gain \(E_7\to E_8\),
\((k,z)=(1,2)\), zero numerical \(bw\) pools and \(F_4=U_f\).
Assume \(J_*=\gcd(G,S)\) has roots \(0,a\) with \(a\) proper,
\(\gcd(G,K)=x-a\) is the sole actual shared head, and
\(\theta=a\) is the actual reverse-core clock.
The local trace at \(a\) is genuinely nonclass and
\(\dim U_f|_a=1\).
After actual local core calibration at the first physical
\(a\) raw, let \((\lambda_2,\nu_2)\) be the literal second
\(a\)-raw unit/head read as defined below.
This excludes
\[
               \nu_2\ne0,\qquad
               \Delta_2=\lambda_2 f(a)+\nu_2 u(a)\ne0 ,
               \quad f=G/J_*,\ u=S/J_* .
\]
It includes the entire signed nonclean-split case
\(bw\ne0\) raw and both scalar coefficients
\(\lambda_2\ne0,\lambda_2=0\).
The scalar-only second read \(\nu_2=0\) and earlier fitted
\(\Delta_2=0\) cases are separate. Nonclass is not replaced
by a coordinate-class decoder.

## 1. Four actual raws and exact calibrations

Use the original trace from
[the zero-bw-pool join](../dirk14-m6-one-two-zero-bw-escaping-fourth-complete/README.md)
and the signed relations in
[the origin-canceled distinct proof §1](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-single-overlap-origin-canceled-proper-distinct-clean/README.md)
before its distinct-clock raw geometry.
Let \(g\) be the true localized \(U_f\) line at \(a\).
The local trace is precisely \(\operatorname{span}(1,w,g)=
\operatorname{Ann}\ell|_a\), of dimension three, so the physical
block has exactly four raws.
No two pairs \((w_i,g_i)\) can be equal: if two were equal,
this codimension-one trace would be exactly the class algebra
of that one equality pair. Likewise \(\ell\) has at least
three nonzero raw entries. Its sum is zero, and support on
just two would force equality of those two pairs.

The
[two actual core clocks](../dirk14-m6-invariant-fourth-two-nonzero-core-clocks/README.md)
bind \(a\) to one of the first two distinct nonzero clocks
with \(g_1\ne0\) at its literal first raw.
Both actual core debuts occur strictly before the second
\(a\) raw. Indeed if \(a\) is the second distinct nonzero
clock this is immediate. If it is the first and a second
\(a\) raw occurred before the next distinct nonzero clock,
the full preceding chronological interval would use only
clocks \(0,a\). For any literal row in that interval let
\(A_0,A_a\) denote the sums of its taps to those clocks,
including the diagonal if applicable.
True \(A1=c\) and \(Ac=c^2/2\) give
\((A_0,A_a)=(0,0)\) at \(0\) and \((a/2,a/2)\) at \(a\).
Induct on tree grade: the unit is constant on these labels;
products preserve that, and each original causal \(A\)
advance of lower-grade profiles uses only those two
aggregate sums against their fixed lower-grade label values.
Thus every true elementary stage profile on this interval
depends only on its clock; this holds even for a row with
same-clock diagonal and arbitrary signed split taps.
Through grade six, both \(g,w\) are therefore equal at the
first two \(a\) raws, contrary to genuine nonclass.
This proves the two actual earlier core calibrations.

For any true profile \(p+wQ+\alpha g\) at \(a\)
that vanishes at the first \(a\) raw, its literal
value at a subsequent \(a\) raw \(j\) is
\[
 \lambda_j p(a)+\nu_j Q(a),\qquad
 \lambda_j=1-g_j/g_1,\qquad
 \nu_j=w_j-g_jw_1/g_1 .
\]
Only the proven \(g_1\ne0\) is inverted.
The projected tuple at the second raw is nonzero
because \((0,0)\) would give \((w_2,g_2)=(w_1,g_1)\).
The whole projected rank on \(1,w\) is two
because the full local trace has rank three.
These are original coefficients, not fictitious
ordinary masses.

## 2. The actual signed no-clean fork and the zero scalar multiplier

Write \(bw=\gamma\ell\).
If \(\gamma\ne0\), any raw with \(g_j\ne0\) has \(b_j=0\)
by real \(bU_f=0\) raw, so \(\ell_j=0\).
Since at least three \(\ell\) entries are nonzero,
\(g\) then is literally supported only on the first
raw and all three other raws have \(\ell_j\ne0,w_j\ne0\).
The true fifth line \(wL(c)\in F_5\),
\(L\in P_1\setminus\{0\}\), and its true \(bF_5=0\)
give \(L(a)=0\).

In general \(L(a)=0\) implies \(u(a)=0\):
if not, every actual head has \(u\ne0\) and the true
\(d(wL)^2\) moment at grade ten agrees with the fitted
square at every exterior head; at \(a\) both the literal
and fictitious fitted contributions are zero by \(L(a)=0\).
The
[original residue calculation §2](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-disjoint-grade-five/README.md)
then forces \(L\propto u\) if \(u\) is affine, or \(L\) constant
if \(u\) is constant. This contradicts nonzero \(L\) and
\(L(a)=0,\ u(a)\ne0\). No shared-head square is otherwise
assumed. Thus on the \(\gamma\ne0\) fork \(u(a)=0\)
and at the second raw \(\lambda_2=1,\ \nu_2=w_2\ne0\)
and \(\Delta_2=f(a)\ne0\). In particular it lies in scope.

If \(\gamma=0\), the original raw \(bw=bU_f=0\) and
positive pool \(\beta_a\) require a genuine clean raw with
\(w=g=0\). Exactly one can occur by the no-repeat profile
property, and it carries the whole \(b\) mass on this clock.
We will not need to assume its chronological position.
When \(\lambda_2=0,\Delta_2\ne0\) and \(\nu_2\ne0\),
then \(u(a)\ne0\) from \(\Delta_2=u(a)\nu_2\), so the
previous implication gives \(L(a)\ne0\) with no division.

## 3. True adapted mismatch bank at the second physical a raw

Normalize \(f\) monic on the five other proper fixed sites \(R\),
and \(T=I[xf]\), \(I p(x)=\int_0^x p(t)\,dt\).
The actual grade-six \(R_6=C(f(c)+u(c)w)+g_0\), \(g_0\in U_f\),
is supported only on the actual \(a\) block and literal terminal:
at all other nonterminal clocks apply the original localized
terminal relation and use \(C\) to erase zero.
At \(a\), choose its true local \(g_0\) to erase the first
\(a\) raw. Then the physical second \(a\) raw \(h\) is
the first actual support, with value \(a\Delta_2\ne0\).
All previous original rows at every clock are literally zero.
The actual advance \(Y=AR_6\) has scalar \(T\) and true
\(U_f+wP_3\) error, zero strictly before \(h\).

Use the same earlier exterior count as the distinct mismatch
proof, with hull \(\Omega\) on those actual earlier exterior
unit detections. There is **no** earlier independent unit/head
detector at \(a\) after its first local core calibration,
since \(h\) is the physical second raw.
The complete earlier \(a\) restriction can be matched
by \(g_1\ne0\) for any scalar/head input; all other earlier
prefix compensations work exactly as in the distinct
formula. For any profile already zero before \(h\)
its actual \(h\) value is
\[
 \lambda_2 p(a)+\nu_2 Q(a)
   =(\Delta_2/f(a))p(a)-(\nu_2/f(a))(u p-fQ)(a).
\]
Thus the protected genuine \(E_6\) bank has the same
literal incoming and outgoing comparisons with
\(\chi=\Delta_2/(\nu_2\Omega(a))\ne0\).
The old diagonal still has the original raw value
\(A_{hh}\); no class change or **any** row deletion.
In particular the corrected input indexed by \(q\)
is made zero through \(h\) by \(q(a)R_6/(\chi a f(a))\),
and its true \(a\) scalar is \(q(a)/\chi\).
No equation divides by \(u(a)\).

For any true \(E_7\) profile zero through \(h\), the
actual later \(a\) raws have the scalar reads
\[
              \bigl(\lambda_j-\nu_j\lambda_2/\nu_2\bigr)p(a).
\]
There is at least one nonzero such coefficient by the full
projected rank two. If this is the first later protected
trace, cancel its same nonzero coefficient on input and
advance to get exactly a true scalar-diagonal comparison.
After its zero read, all other \(a\) raws are silent on
that smaller protected subspace, by the same formula.
The existence of a true later nonterminal test is paid by
the nonzero index-one scalar on this actual detector.
Thus the original later clean \(a\) scalar read in the
distinct theorem is replaced exactly where needed, even
when this new detector has a zero ordinary weight or
a nonzero \(w\) value.

## 4. All forward count tests, including a vertical second detector

For \(\lambda_2\ne0\), every proof in the
[forward mismatch dispatch §2](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-single-overlap-origin-canceled-proper-distinct-complete/README.md)
applies with the actual reduced read just paid:
- At a grade-four/five scalar first-support test
  \(x\Omega\) plus its actual core match, the nonzero
  literal \(h\) value is \(\lambda_2 a\Omega(a)\).
  The pure commutators whose head polynomial is
  exhausted by earlier exterior roots lie in \(U_f\),
  and are *literally zero* because both actual core
  debuts were earlier.
- When a pure \(F_6\) or \(F_7\) commutator is zero
  through \(h\), its additional actual \(a\) head
  root is paid by \(\nu_2\ne0\) after the first core
  read, not by the bare raw value of \(w_h\).
- Grade-six primitive caps use the authentic same
  \(\chi\) formula and the true later scalar detector
  above. If both independent projected reads at \(a\)
  have occurred, further same-clock raws are silent
  on the protected subspace.
All other earlier and later raw types use the true
global core calibration, and every imported vector
is at most grade seven. The parent auxiliary grade-eight
relation for uncorrected \(Y\) in the \(j=2\) common
ingress is not imported or used.

For a vertical second detector \(\lambda_2=0\),
\(\nu_2L(a)\ne0\) by §2.
Counts \(6,7\) and five use only the same genuine
grade-six weighted caps and literal pivot comparison,
not a nonzero scalar-first read, so these contradictions
are unchanged.
At count four choose a genuine \(E_5\) scalar/head
input using \(wL\) and scalar \(p\in P_4\) with
\(p(0)=0\), \(p(t)=-W(t)L(t)\) at the four prior
exterior fitted heads. It is zero before \(h\)
after actual core matching, and its true \(h\) value
is \(\nu_2 L(a)\ne0\).
The pure \(F_7\) commutator is killed by four prior
head roots and two actual core debuts, hence its
literal \(h\) diagonal contribution forces \(A_{hh}=0\).
This supplies the only previously missing premise of the
count-four spectral/next-raw calculation.

For \(1\le j\le3\), take true grade-four
\(P=(x\Omega)(c)+g_0\), matching the complete earlier
prefix by local core. Its literal \(h\) value is zero
since \(\lambda_2=0\) and it has no head component.
Then \(AP\in E_5\) is zero through \(h\) and has
scalar \(I[x\Omega]\) and pure error \(g'+\mu wL(c)\).
The actual effective \(h\) read gives
\(\mu\nu_2 L(a)=0\), so the whole head term is zero.
Each earlier exterior unit read now forces
\(I[x\Omega](t)=0\) there.
This nonzero primitive has a double root at each of the
\(j\) earlier exterior heads and at zero (its derivative
is \(x\Omega\)), impossible for degree \(j+2\).

For \(j=0\) choose the first later raw nonzero on the true
\(E_7\) subspace zero through \(h\); the protected index-one
\(a\) read above guarantees it exists before terminal.
As before, its numerical clock \(s\ne0\) is an actual
new fitted exterior, a fixed scalar detector, or the next
\(a\) scalar detector. After the earlier true core
calibrations, scalar-only zero-head profiles have a
nonzero calibrated scalar multiple at each of these.
Take genuine grade-four \(P=(x(x-s))(c)+g_0\);
it matches the original earlier prefix (\(\Omega=1\)),
is zero at vertical \(h\), and is zero at the actual new
raw by \(p(s)=0\). Thus its advance is zero through that
raw even if its diagonal is nonzero.
The actual earlier vertical h read kills its entire
\(F_5\) head component as above.
At the new actual row, its scalar primitive must therefore
vanish, contradicting \(I[x(x-s)](s)=-s^3/6\ne0\).

This closes all genuine second-raw mismatch with nonzero
head coefficient, including the entire original signed
\(bw\ne0\) fork. Scalar-only and fitted second detectors
are not assumed to satisfy these normalized equations.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Both modes verify the exact original pins and rerun all
fixed mismatch arithmetic. The four-raw calibration,
causal two-clock induction and vertical tests are the
actual proof above. No compiler or unrestricted bound.
