# Complete raw-coordinate census for the single-clock noncore quadratic

**Theorem.** Retain the real strict width-nineteen ordinary ERK12
aligned full-spread two-escape chart, and suppose its genuine
second adjoint \(h\) is supported on one numerical clock. Use
forward abscissa \(a\) for that clock, so \(h\odot c=ah\).
Assume the true quadratic \(d=Ac-c^{\odot2}/2\) is outside
the invariant pure core of \(F_6\). Write \(g=hA\) and
\[
 W=\mathbb Rh\oplus gP_2(C)\oplus\mathbb R\sigma,\quad
 F_6=dP_4(C)\oplus wP_1(C),\quad Bd=\lambda h .
\]
Here \(P_j=\mathbb R[X]_{\le j}\).
Then \(Bw\notin\mathbb Rh\), and the ordinary raw pure
kernel is exactly
\[
 F_6\cap\ker B=
 \begin{cases}
      dP_4(C),&\lambda=0,\\
      ((C-aI)d)P_3(C),&\lambda\ne0 .
 \end{cases}
\]
Put \(m=5\) or \(4\), respectively, and \(v_0=d\) or
\((C-aI)d\), respectively. Let \(D\) be the set of literal
nonzero \(v_0\)-coordinates. All of them are nonorigin,
raw and \(h\)-silent, and there are at least \(m+1\) distinct
\(v_0\)-clocks.

Let \(k\) count their distinct clocks with an individual
nonzero \(g\)-entry, and let \(\delta\in\{0,1\}\) measure
whether the restriction of \(\sigma\) to \(D\) is independent
of \(gP_2(C)|_D\). The exact physical count is
\[
                         |D|=m+\min(3,k)+\delta .
\]
The following alternatives are exhaustive:
* If the numerical pools of \(g\odot v_0\) are nonzero,
  at least \(m+3\) distinct nonzero pools occur, and
  \(|D|=m+3+\delta\).
  For \(\delta=0\), all \(D\)-positions are singleton
  \(g\)-active clocks with nonzero \(g_i(v_0)_i\).
  For \(\delta=1\) there is at most one additional
  physical position beyond those \(m+3\) distinct
  nonzero pools.
* If all the pools of \(g\odot v_0\) vanish, then
  \(\delta=1,\ k\le3,\ |D|=m+1+k\).
  Exactly \(m+1\) distinct \(v_0\)-clocks occur, all with
  nonzero pooled \(\sigma\odot v_0\). At each of the \(k\)
  \(g\)-active labels there are precisely two active
  physical peers with opposite \(g\)-reads; at all
  other labels there is just one \(g\)-silent site.

When \(\delta=1\) and at least three \(g\)-active \(D\)-labels
occur, the genuine product \(g\odot d\) has the exact
global form
\[
                         g\odot d=\gamma h+gP(c),
\]
where \(P\) is the forward uniform quadratic fit of
\(d\) (nonzero \(d_i=P(c_i)\), degree one or two).
Consequently every \(g\)-active clean site away from
\(h\)'s clock is at a root of \(P\).

These are exact original-coordinate raw-support and
clock restrictions, not a full single-clock exclusion.
The unrestricted ERK12 interval remains **19--20**.
This is a written rank/moment proof, not a new Lean-native
certificate.

## 1. The kernel of the ordinary diagonal map

Use grade equal to rooted size minus one. The
[two-escape structure theorem](../erk12-nineteen-aligned-five-seven-two-escape-structure/README.md)
already gives \(Bd=\lambda h\), the noncore forward flags
\(F_3=dP_1,\ F_4=dP_2,\ F_5=dP_3+\mathbb Rw,\ F_6=dP_4+wP_1\),
and the stated uniform \(P\)-fit, with \(P(0)\ne0\) and
at least six distinct active \(d\)-clocks.
The actual maximal invariant row space is \(\mathbb R h\);
on the column side the maximal invariant pure core has
rank at most three. The actual \(E_7,E_8,E_9\) are the
annihilators of \(\langle h,g,gC\rangle,\langle h,g\rangle,
\mathbb R h\), respectively.

The [nonlocalized ordinary image theorem](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-nonlocalized-image/README.md)
forces \(Bw\notin\mathbb R h\), as \(Bd\in\mathbb Rh\).
The two vectors \(Bw,BCw=C Bw\) are independent modulo
\(\mathbb Rh\). Otherwise \(C Bw\) would lie in
\(\mathbb Rh+\mathbb R Bw\), making this larger
subspace of \(W\) invariant under the diagonal \(C\),
contrary to its actual maximal invariant part
\(\mathbb Rh\). Therefore the genuine full sixth
spread gives \(\operatorname{rank}BF_6=2\) when \(\lambda=0\),
and rank three when \(\lambda\ne0\).
In both cases any combination in its kernel must have
both coefficients of the \(wP_1\) head zero because
their two images are independent modulo \(h\).
Furthermore \(B(d\,T(c))=\lambda T(a)h\) for every
polynomial \(T\). This proves the exact kernel displayed
in the theorem.

If \(\lambda=0\), the original product \(h\odot d\)
is localized on the \(h\)-clock and lies in \(L_4\subset W\)
by the true total grade \(2+2+7=11\) and the exact \(E_7\).
Consequently it is a scalar multiple of \(h\).
The first nonzero reflected ordinary score in the
[single-clock resonance](../erk12-nineteen-aligned-fifth-single-clock-resonance/README.md)
has both \(b_i\ne0\) and \(h_i\ne0\), by its initial
strict primitive. Since \(Bd=0\), \(d_i=0\) there, so
that scalar multiple is zero. Hence \(h\odot d=0\).

It follows that the specified \(v_0\) is raw and \(h\)-silent
in either case: in the second case the \(C-aI\) factor
kills the entire \(h\)-clock. Its literal origin read
is zero. Its distinct nonzero clock count is at least
six when \(\lambda=0\) and at least five otherwise
(remove at most one numerical label from the original
noncore \(d\)). In particular \(v_0\) is noncore: an
invariant pure subspace containing it would also
contain all its independent clock localizations, at
least five, which cannot fit the actual core of rank
at most three.

For future reference the number \(r\) of all nonorigin
raw physical coordinates is at most ten when
\(\lambda=0\) and at most eight otherwise.
Indeed the entire nonorigin raw plane intersects \(E_6\)
in an \(m\)-dimensional space by the anchored raw
Gram argument below and the just-computed ordinary
kernel. Its restricted row rank is at most five in
general; when \(\lambda\ne0\), every \(h\)-active
coordinate is living by \(Bd=\lambda h\), so the
raw restriction has rank at most four.

## 2. Exact support dimension and the pooled alternatives

Identify \(D\) also with its coordinate plane.
Every \(u\in E_6\cap D\) has true scalar model \(p\)
of degree at most six, anchored at zero by its
origin read. It is raw, so its ordinary moments
through degree five are zero. Write \(p=XR\);
the weighted Gram \(\int_0^1 XR^2=0\) gives \(p=0\).
Consequently \(E_6\cap D\) is pure.
The whole ordinary pure kernel \(v_0 P_{m-1}(C)\)
is supported in \(D\), and conversely every pure
column in \(D\) is raw. Thus
\[
                  E_6\cap D=v_0 P_{m-1}(C),\qquad
                  \dim(E_6\cap D)=m .
\]
The true \(W\) restricted to \(D\) is
\(gP_2(C)|_D+\mathbb R\sigma|_D\) because \(h=0\) there.
The first rank is exactly \(\min(3,k)\) by Vandermonde
on the individual \(g\)-active labels, and adding
the possible complement gives \(+\delta\).
The dimension of its kernel on that coordinate plane
proves the asserted exact physical count.

For a numerical clock \(x\), let \(v_0^x\) be the
localization of \(v_0\) to that fibre. Since \(W\)
annihilates \(v_0 P_{m-1}(C)\), the numerical pools
of \(g\odot v_0\) have moments
\[
                    g C^j v_0=0,\qquad 0\le j\le m+1 .
\]
This uses all three genuine \(gP_2\) marks and the
\(m\) pure \(v_0\) marks. If these pools are not all
zero, at least \(m+3\) distinct nonzero pools exist
by Vandermonde; in particular \(k\ge m+3\), so
\(|D|=m+3+\delta\).
If \(\delta=0\), each physical position is then
already occupied by a distinct necessary nonzero
pool. If \(\delta=1\), at most one physical position
beyond those necessary distinct labels remains.
This proves the first alternative, allowing a zero
pool or a genuine duplicate numerical label in the
extra position.

Now suppose every pool of \(g\odot v_0\) vanishes.
If \(\delta=0\), every \(v_0^x\) would annihilate
the restricted \(gP_2\) and its dependent
\(\sigma\)-restriction; it would then belong to
\(E_6\cap D\) and be pure, making \(v_0\) core.
This contradiction forces \(\delta=1\).
The same localization argument shows that not all
pools \(\sigma v_0^x\) vanish. They have their
first \(m\) moments zero by the genuine
\(v_0 P_{m-1}\)-marks, so at least \(m+1\) distinct
nonzero pools occur.
On each \(D\)-fibre, all \(v_0\)-values are one
common nonzero value: it equals \(P(c)\) or
\((c-a)P(c)\) according to the case. Thus a zero
\(g\odot v_0\) pool at a \(g\)-active label requires
at least two individual nonzero \(g\)-reads.
There are consequently at least \(m+1+k\)
physical positions in \(D\).
The exact count \(|D|=m+\min(3,k)+1\) proves
\(k\le3\) and equality of all those budgets.
We have exactly \(m+1\) distinct clocks, every
\(\sigma\odot v_0\) pool there is nonzero, and
each \(g\)-active fibre has exactly two active
peers with opposite \(g\)-reads. The other labels
are singletons, \(g\)-silent.

At each such paired \(D\)-label the true \(w\)-reads
must differ. Otherwise the two physical peers,
both with the same \(c,d\), have equal
\(E_6=P_6(c)+F_6\) features. Their axis difference
would be a localized row in \(K=\mathbb Rh\),
which is impossible since \(h\) is zero on \(D\).
This remains true at the numerical \(h\)-clock
itself if \(D\) happens to contain silent dirty
peers there.

## 3. The extra polynomial restriction when the complement is genuine

The genuine product \(g\odot d\) annihilates \(E_6\)
by total grade \(3+2+6=11\), so it has a unique
representation in the exact row flag
\[
               g\odot d=\gamma h+gT_2(c)+\zeta\sigma,
                            \qquad \deg T_2\le2 .
\]
On \(D\), the true \(d=P(c)\) and \(h=0\).
If \(\zeta\ne0\), the restriction gives
\(\sigma|_D=g(P-T_2)|_D/\zeta\), a member of
\(gP_2|_D\), contrary to \(\delta=1\).
Hence \(\zeta=0\). At each \(g\)-active \(D\)-label
we have \(P(c)=T_2(c)\). Three such distinct
labels force the two degree-at-most-two polynomials
identical. The global row identity in the theorem
follows, not just a local fit on raw positions.
In particular on a genuine clean site \(d=0\)
away from the \(h\)-clock, it gives \(g_iP(c_i)=0\),
so any individual active \(g_i\ne0\) there requires
one of the at most two roots of the actual fit.

This restriction in particular holds in the
nonzero-pool alternative with \(\delta=1\), since
there at least \(m+3\) distinct \(g\)-active
\(D\)-labels have already been proved.

All these arguments are in actual original physical
coordinates; they neither identify arbitrary peers
nor assert ordinary order for a restricted tableau.
They use only the exact prior rank and nonlocalized
image lemmas. No new arithmetic, numerical tableau
search or Lean-native certificate is needed.
