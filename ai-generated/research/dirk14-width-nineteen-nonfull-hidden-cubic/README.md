# Real DIRK14 width nineteen: the non-full nonterminal cubic is jointly silent

**Result.** An original real ordinary lower triangular order-14
width-19 tableau with \(C(2)\), non-full \(E_{11}\), and \(c_s\ne1\)
has **original** \(D_1=0\), full \(E_{12}\), and a normalized (in
fact unchanged) true quadratic adjoint \(d=D_2\) with at least six
distinct physical support labels. Its true forward cubic
\(h=Ac^2-c^3/3\) is jointly pointwise silent,
\[
                       b\odot h=d\odot h=0 .
\]
This holds without a terminal mark, any scalar-support assumption,
individual weight signs, or a guard on the placement of clean
clock one. It does not exclude this whole staircase.

## 1. Original ranks and exact quadratic band through the sixth

The [original ingress](../dirk14-width-nineteen-original-rank-ingress/README.md)
gives the sole non-full ranks \((f_6,f_7)=(5,6)\),
\((e_6,\ldots,e_{11})=(12,14,15,16,17,18)\), and the
actual last weight \(b_s\ne0\) by literal trimming. The actual
first row is zero by \(C(2)\); pure vectors vanish there.
True outgoing/incoming Hermite excludes clock invariance of
both \(F_6\) and \(F_7\) at their unit step. Thus
\(F_7=F_6+CF_6\).

Use the legal last-row \(D_1\) correction of the
[non-full adjoint audit](../dirk14-width-nineteen-nonfull-quadratic-adjoint/README.md).
It is the same grade-through-thirteen exact preservation here,
regardless of \(C(2)\). Work initially in that corrected
representative \(D_1=0\), in reverse physical order
\(N=A^{\mathsf T}\) fully reversed, \(Y=1-C\) reversed,
\(v=b\) reversed. With \(t=1-c_s\ne0\),
the actual first reversed diagonal is \(t\), so \(d=D_2\)
has first entry \(v_1 t^2/2\ne0\).
Put \(M_j=\operatorname{Ann}E_{13-j}\).
The actual ranks \(j=2,\ldots,6\) are \(1,2,3,4,5\).
All signed primitive discrepancies, products and advances
below are paid on those spaces. The
[quadratic adjoint audit](../dirk13-real-seventeen-quadratic-adjoint-flag/README.md)
excludes \(1,2,3,4\) support labels using exactly these
ranks, \(t\ne0,d_1=v_1t^2/2\ne0\), \(D_1=0\),
and moments through degree twelve; its singleton repair
only needs degree ten after subtraction. There is no use
of the physical width seventeen in those linear tests.
If there were five labels, \(M_6=dP_4(Y)\) would be
clock-invariant by interpolation on the five support labels,
making \(E_7\) invariant. That is impossible by the
[zero-origin radical argument](../dirk14-width-nineteen-nonfull-terminal-one-exclusion/README.md),
§2, which uses neither endpoint marking nor \(D_2=0\).
Thus \(r_d\ge6\) and
\[
                  M_j=dP_{j-2}(Y),\quad 2\le j\le6.
\]
Since \(M_2=\mathbb R d\) is not clock-invariant,
\(C E_{11}\not\subset E_{11}\). Therefore \(E_{12}\) is
genuinely full. This rank was preserved by the correction:
the **original** \(D_1\in\operatorname{Ann}E_{12}\) was
already zero, and \(d\) is its original \(D_2\).

At grade seven we only have \(dP_5(Y)\subset M_7\),
codimension one: \(\dim M_7=19-e_6=7\). We do not
assert unrestricted grade-seven reverse reads along \(d\).

## 2. The single possible clean origin repays the seventh grade

Call a physical coordinate *clean* for this calculation if
\(d_i=0,b_i\ne0\); numerical repetitions are not folded.
At any such coordinate \(e_i\in E_7\) by \(M_6=dP_4\).
Also \(bF_6\subset M_6\) is the genuine \(6+7=13\)
ordinary pairing, so \(F_6\), and then \(F_7=F_6+CF_6\),
vanish there.

If a clean coordinate \(i\) has reflected \(y_i=0\)
(\(c_i=1\)), its scalar profile in \(E_7\) must be the
same fixed \(G=xD\) as the true marked case. Indeed its
first forward value is zero, its value at \(c_i=1\) is
one, and tests against \(b(1-c)P_5(c)\) give the Jacobi
orthogonality in the [terminal-one argument](../dirk14-width-nineteen-nonfull-terminal-one-exclusion/README.md).
A second clean row \(j\) at the same clock is impossible:
the profile \(G(1)=1\) and all \(F_7\) vanish at \(j\),
although \(e_i(j)=0\). Moreover \(e_i\notin E_6\), since
the same \(x(1-x)\) Gram applied to a degree-six profile
would kill it, leaving an impossible pure \(e_i\) with
\(b_i\ne0\). Consequently the exact grade-seven slice is
\[
              M_7\cap\{\omega_i=0\}=dP_5(Y).
\]
The codimension-one count follows from \(e_i\notin E_6\);
the six displayed directions vanish there since \(d_i=0\).
This is **not** an invariant zero-at-\(i\) flag. We use
the slice only on actual inputs identically zero through
this row in reversed chronology. Causality then makes
their first or second \(N\)-images and \(Y\)-multiples
zero at \(i\). A primitive discrepancy also vanishes
there since \(JP(0)=0\) for every scalar profile \(P\).
Thus any genuine \(M_7\) discrepancy or commutator of
such a specifically masked input lies in that slice
and vanishes at all clean rows.

## 3. Complete physical split for the cubic contrast

The true \(h=Ac^2-c^3/3\ne0\) (the first proper forward
clock would otherwise require diagonals \(c/2,c/3\)).
Write
\[
       dh=dP(Y),\quad bh=dL(Y),\qquad \deg P\le3,\ \deg L\le1 .
\]
Indeed \(d\) kills \(F_3E_8\subset E_{11}\), so \(dh\in M_5\),
and \(bh\in M_3\) by the actual \(3+10=13\) pairing.
Use the grade-three signed contrast \(\theta=bP(Y)-dL(Y)\).
It is actually zero on every \(d\)-active row by the two
equalities, and on every joint zero row, hence supported
only on actual clean scalar rows. If \(P\ne0\), every
nonzero polynomial mask used below (of degree at most two)
gives a nonzero actual contrast: pair it with its own
scalar profile to get the positive scalar square integral,
degree at most ten; the signed \(d\) term vanishes by its
moments through eleven. This assures the needed distinct
physical debuts, not just scalar model zeros.

At a first nonzero row of any such signed input of grade
\(j\), the true commutator \(YN-NY-N^2\) is in \(M_{j+2}\)
and has entry \(-N_{kk}^2\) times its actual first entry
at row \(k\). Here signed scalar profiles cancel by
\(xJ-Jx=J^2\) and the true marked errors advance genuinely.
When this commutator vanishes at the clean pivot, the
literal diagonal is zero. If \(N\) then reads that whole
prefix as zero, each genuinely paid primitive discrepancy
which is zero there forces its scalar primitive value
to vanish because \(b_k\ne0\). Use only this principle
and the explicit grade-seven slice in §2:

* If the first nonzero \(\theta\) is at the clean
  reflected origin \(i\), use \(Y\theta\) and
  \((Y-u)Y\theta\), where \(u\ne0\) is the first proper
  pivot. Both inputs are zero through \(i\), so every
  required \(M_7\) read has the declared refund. Grades
  four and five give exactly the three plus two
  primitive moments on the degree-at-most-four profile
  \(xP(x)\), as in the
  [universal quartic determinant](../dirk14-width-nineteen-nonc2-joint-quartic-silent/README.md).
  Its two nonzero distinct clocks need not be positive:
  rescaling by \(u\ne0\) only multiplies the integrals
  by powers of \(u\). That determinant excludes \(P\ne0\).
* If the first nonzero \(\theta\) is at a proper \(u\ne0\)
  and the first nonzero \((Y-u)\theta\) is a proper
  \(w\ne0,u\), the original grades are just three and four.
  The two commutators cost \(M_5,M_6\); the three plus two
  primitive moments cost at most \(M_6\). Apply the same
  universal determinant directly to \(P\).
* The remaining mixed order is first proper \(u\), then
  the clean origin \(i\) as the first nonzero of
  \((Y-u)\theta\). The unmasked first cut, paid through
  \(M_6\), gives \(J[x^kP](u)=0\) for \(k=0,1,2\);
  hence \(P(u z)\) is a nonzero multiple of shifted
  \(L_3(z)=20z^3-30z^2+12z-1\) by the real positive
  degree-two Gram. Now \(Y(Y-u)\theta\) vanishes through
  \(i\); its first nonzero pivot is a proper \(w\ne u,0\).
  Its grade-five commutator in \(M_7\) and its two
  primitives in \(M_6,M_7\) have the precise slice refund.
  Scaling \(T=w/u\), the resulting tests are
  \(J[z(z-1)L_3](T)=J[z^2(z-1)L_3](T)=0\).
  Their exact factors are
  \[
  \frac{T^2(T-1)^2}{6}q(T),\qquad
  \frac{T^3}{420}R(T),\\
  q=20T^2-20T+3,\qquad
  R=1200T^4-3500T^3+3528T^2-1365T+140 .
  \]
  For \(T\ne0,1\), these would imply \(q=R=0\). But
  \(5R=(300T^2-575T+262)q+140T-86\), forcing
  \(T=43/70\), where \(q=-426/245\ne0\).
  This final mixed chronology is impossible as well.

Therefore \(P=0\), \(dh=0\), and \(bh=0\) pointwise
(use \(h_i=P(y_i)\) at \(d_i\ne0\) and the second
signed equality on the remaining rows).

## 4. A genuine core before any support cut

The literal coordinate ideal
\(K=\{z:z_1=0,\ b\odot z=d\odot z=0\}\) contains \(h\).
It is in \(E_7\) by \(M_6=dP_4\); its scalar profile
of degree at most seven is orthogonal to \(P_6\)
and vanishes at zero, hence zero. Thus \(K\subset F_7\).
Since \(CF_6\subset F_7\), the kernel of \(C:F_7\to
E_8/F_7\) is \(F_6\) by the actual noninvariance and
the unit \(F_7/F_6\). In particular any invariant
subspace of \(F_7\), including \(K\), is in \(F_6\).
Its literal physical axes are genuine ghosts of grade
at most six other than the actual forward first row.
The largest clock-invariant \(U\subset F_6\) satisfies
\(1\le\dim U\le3\) by \(h\ne0\) and the outgoing
three-detector Hermite cut. No support branch of
\(D_2\) was assumed in this reduction.

## Exact replay and Lean boundary

~~~sh
python3 -B verify_inputs.py --repo /path/to/RKResearch
python3 -B replay.py
lean -j1 HiddenCubic.lean
sha256sum -c SHA256SUMS
~~~

The exact rational replay checks the two normalized mixed-order
primitives, the cleared remainder, and the exceptional evaluation.
Module-style Lean checks the same cleared polynomial identities
and the elementary rank bound. Causal prefixes, moment and
positive Gram arguments, and signed flag membership above are
mathematical, not a native whole-tableau proof.
