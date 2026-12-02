# Two physical repeated pairs with both early anti-twin axes: an actual order-twelve obstruction

Use the same true two-contact dense \(F_8\) forward bank,
literal contact folds, attachment \((I_X-BE)D\), and 13
raw suffix rows as in the
[distinct-label adjoint analysis](../erk12-f8-distinct-13-raw-adjoint-high).
Instead of 11 distinct regulars, assume the 11 physical
noncontact suffix histories consist of two pairs at two
distinct clocks, and seven singletons, so there are nine
distinct regular labels. Neither pair is merged. The first
physical regular in reverse chronology is the singleton
\(T=0\), with nonzero ordinary weight. Assume all pooled
adjoint deviations through word length three vanish, and
that the original through-length-three deviations span
both anti-twin directions physically.
Then no ordinary-order-twelve tableau exists in this
scope. All other output weights, including both combined
pair weights, can be signed or zero. No overall width-19
conclusion follows.

The proof treats actual per-history words and only then
projects their sums. It covers simultaneous anti-twin
birth at grade two, or an actual second anti born at grade
three, whenever the stated hypotheses hold.

## Genuine pooled order bounds and the high test

Use \(T=1-X\), contacts \(1,a=1-\rho\),
\(P(T)=(T-1)(T-a)\). Write \(W_w\) for actual words of the
reverse weighted primitive \(M\) and clock marks, starting
at the actual output column \(\lambda\), and \(f_w\) for
their nominal polynomial. Let \(\pi\) sum the physical
histories at each regular label, \(\bar\lambda=\pi\lambda\),
and \(N_9\) be the monic hull of the nine distinct regular
labels. For the pooled deviations the necessary
original envelope is
\[
 \pi(W_w-\lambda f_w)(t)=\frac{q_w(t)}{P(t)N_9'(t)},
 \qquad \deg q_w\le |w|-2\quad(|w|\le5).
\]
Indeed the same original one-large-child telescope
works, using the common source at a repeated clock only
on the **output of a word**, not on its actual inputs.
At each next length \(j\), the genuine eligible bottoms
through size \(12-j\) give quotient space
\(\mathcal P_{9-j}\) after dividing by \(P\).
With nine rather than eleven labels, its cardinal
annihilator is precisely degree at most \(j-2\).
At interior transitions the degree bound is now even
smaller than in the distinct-label proof. In particular
no grade-one pooled error is allowed, but the actual
grade-one error may be anti-twin. At length six the high
adjoint equations of the distinct-label proof are still
the genuine original requirements **on the physical
histories**.

Let \(K=\ker\pi\), spanned by
\(e_p=e_{p_1}-e_{p_2}\), \(e_b=e_{b_1}-e_{b_2}\), where
the two subscripts at each label are ordered by physical
reverse chronology. By hypothesis the deviations through
length three are all in \(K\) and span it; hence the high
backward covector
\(\xi_h=M^\top(h(1-T_i))_i\), for each true size-six
source \(h\), is equal on both copies of each pair.
The actual pure conditions and subtraction of pure clock
inputs give
\[
 \sum_{\rm all\ labels}\bar\lambda_i\xi_h(i)f(T_i)
       = I_1(J_h f),\qquad
 \sum_{\rm reg}\frac{\xi_h(i)q_w(T_i)}{P(T_i)N_9'(T_i)}=0,
 \qquad J_h(T)=\int_0^{1-T}h(X)\,dX .
\]
Contact entries of \(\xi_h\) are zero; the first equality
is for all \(f\in\mathcal P_5\).

The polynomial span \(S=\mathrm{span}\{q_w:|w|\le5\}\)
is contained in \(T\mathcal P_2\), since the first raw
regular is the singleton zero and every deviation is
zero there. It cannot equal \(T\mathcal P_2\).
If it did, the factor \(T_i\) would cancel in
\(N_9'(T_i)\) on the eight other regular labels.
The second displayed equality gives the genuine
\(\xi_h=U_h=Pp_h\) there, \(\deg p_h\le4\).
The pure equations then imply
\[
 I_1((U_h-J_h)f)=\bar\lambda_0
                    (U_h(0)-\xi_h(0))f(0)
                   \quad(f\in\mathcal P_5).
\]
Since \(U_h-J_h\) vanishes at 1 and has degree at most six,
its quotient by \(T-1\) is in the one-dimensional
orthogonal complement of \(T\mathcal P_4\) for positive
weight \(1-T\) on \(\mathcal P_5\). The mean is nonzero
on some true \(h\) by the
[mean theorem](../erk12-f8-dense-five-nonzero-sixth-mean),
so this residual line has nonzero evaluation at \(a\).
It follows that \(\xi_h=J_h\) on all regulars whenever
\(I_\rho h=0\), including the origin by the \(f=1\)
equation and its live mass. Order the distinct regular
labels by **last occurrence**. The last label \(w\) has
\(\xi_h(w)=0\) by its last copy; at the penultimate label
\(v\) its last copy can receive backward only from
histories at label \(w\) (contacts have zero source).
Hence \(\xi_h(v)\) is a fixed multiple of \(h(1-w)\).
This is the actual last-two contradiction of the
distinct-label proof: the mean-zero primitive space of
dimension at least two would equal
\(z^2(z-1)^2(z-z_w)\mathcal P_1\),
\(z=(1-T)/\rho\), yet its evaluations at distinct
\(z_v,z_w\) would have to be proportional on \(\mathcal P_1\).
Therefore \(\dim S\le2\).

## Strict last-occurrence pooling and the two true payments

There is a nonzero grade-two original deviation in \(K\):
take the first physical nonzero regular with nonzero
ordinary weight. The actual \(M C_T\lambda\) there sees
only zero marked earlier weights, whereas its pure target
\(\lambda_i T_i^2/2\) is nonzero. It lies in \(K\) by the
assumed through-three pooled exactness. Its actual \(M\)
image also pools to zero by subtracting the pure
\(\lambda f\) input in grade three. Hence
\(\operatorname{rank}(\pi M|_K)\le1\).

If the rank is zero, \(M\) descends to a strict matrix on
the pooled labels in last-occurrence order: the pooled
columns into any receiving group are identical for the
two donors of either pair, and choosing the latest donor
makes every forbidden chronology entry zero. This
quotient cannot pay both pure first and second primitives:
at its first nonzero live label the earlier \(\bar\lambda T\)
data vanish, but the exact second primitive would be
\(\bar\lambda T^2/2\ne0\).

In rank one let \(d\ne0\) span the image on the original
regular labels, with \(\pi M e_p=u_p d\) and
\(\pi M e_b=u_b d\).
Because \(K\) is earned through length three, \(d\) is a
genuine pooled grade-four discrepancy, up to a scalar,
by applying \(M\) and subtracting the corresponding pure
model. Its nonzero cofactor \(q_d\) and its genuine clock
mark \(Tq_d\) are independent and belong to \(S\).
Thus \(S=q_d\mathcal P_1\).
Every other genuine grade-four cofactor is proportional
to \(q_d\): if \(q_d\) has degree two this follows from
the degree-two cap at grade four. If \(q_d\) has degree
one, any nontrivial \(Tq_d\) component at grade four
would give a degree-three term outside \(S\) on marking
through grade five. Consequently the original cubic
pure input has
\[
 \pi M(\lambda T^3)-\bar\lambda T^4/4=\beta d
\]
for a real scalar \(\beta\).

Let \(\overline M\) use the pooled column of the latest
physical donor at each numeric label; this is strictly
causal in last-occurrence order, without assuming any
raw pair is literally equal. For a pure clock input
\(f\) the original read is exactly
\[
 \pi M(\lambda f)=\overline M(\bar\lambda f)+d\,\ell(f),
 \qquad
 \ell(f)=\lambda_{p_1}u_p f(p)+\lambda_{b_1}u_b f(b).
\]
This follows by subtracting the last donor column from
the first at each pair; its remainder is precisely
\(\lambda_{p_1}\pi M e_p\) or
\(\lambda_{b_1}\pi M e_b\), not a fitted scalar column.

Let \(x,y\) be the first and second nonzero regular
labels with nonzero aggregate output mass in this
strict group order. They exist: otherwise the origin,
the two contacts, and at most one other label would
support quadrature exact through eleven, although the
square of their nodal hull has degree at most eight
and positive integral. On the first live \(x\) the
genuine nominal \(T,T^2\) payments have no earlier
nonzero live donor, so
\[
 d(x)\ell(T)=\bar\lambda_x x^2/2,\quad
 \ell(T^2)/\ell(T)=2x/3,\quad
 (\ell(T^3)-\beta)/\ell(T)=x^2/2 .
\]
The last relation is the true grade-four identity,
and the first guarantees the only new denominator.
At \(y\) let \(U=d(y)\ell(T)\) and
\(V=\overline M_{yx}\bar\lambda_x x\).
All three original pure reads require
\[
 U+V=\bar\lambda_y y^2/2,\quad
 (2x/3)U+xV=\bar\lambda_y y^3/3,\quad
 (x^2/2)U+x^2 V=\bar\lambda_y y^4/4 .
\]
The first two make the last residual
\(-\bar\lambda_y y^2(y-x)^2/4\ne0\).
This contradiction uses only the actual original
words, including when one or both net twin masses
are zero.

## Replay

Run **python3 -B verify.py** and **sha256sum -c MANIFEST.sha256**.
The replay checks the exact last-occurrence decomposition on
all ordered two-pair placements of the toy raw coordinates
and the exact final three-read eliminant. The general rooted
grade and strict group-order arguments are written above.
