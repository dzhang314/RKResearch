# A rational nine-row forward bank with two independent actual sixth-source means

This gives a **literal strict nine-row** Runge–Kutta
forward bank with an exact dense-five polynomial decoder,
three exact evaluation and primitive contacts
\(X=0,1/2,1\), and actual size-six source rank two.
Unlike the original nine-row forward bank of the
[real 20-stage order-twelve method](../erk12-f9-offmesh-interleaved-repeat-twelve),
its two nonzero-contact integration functionals are
**independent** on the original size-six source space.
The new array is an exact entrance, not an ordinary
order-twelve method or stage bound. No reverse tail has
yet been attached.

The actual rank drop comes from one new truthful
evaluation applied to a particular size-six discrepancy
of the original eight-row decoder. Both physical contact
integrals of the correction are zero, so this is not a
decoder-only interpolation with unearned row fusions.

## A constructive projection

Use the
[variable dense-five eight-row bank](../erk12-twenty-f8-dense-five-regular),
normalized so that its old truthful horizon is one;
denote its genuine decoder by \(D_8\). The verified
normalized size-six sources span the rank-three space
\[
 H=\ker\bigl(\Lambda:X(X-1)\mathcal P_3\to\mathbb R\bigr),
 \qquad \Lambda(f)=f(a)-\omega f(b).
\]
Here \(\Theta\) is the original unscaled horizon,
\(v=\Theta(12\Theta^2-45\Theta+40)/(15(\Theta-2)^2)\),
\(a=v/\Theta,\ b=2/\Theta\), and
\(\omega=v^3(3v^2-15v+20)/16\).
Let
\[
 g_j=\bigl(X^{j+2}(X-1)^2\bigr)',\qquad j=0,1,2 .
\]
Whenever \(\Lambda(g_0)\ne0\), set
\(\sigma=\Lambda(g_1)/\Lambda(g_0)\). If
\(\sigma\notin\{0,1\}\) then the genuine mode
\(P_*=g_1-\sigma g_0\) lies in \(H\), has degree
four, and
\[
 JP_*(X)=X^2(X-1)^2(X-\sigma),\qquad
 P_*(\sigma)=\sigma^2(\sigma-1)^2\ne0 .
\]
Here \(J\) integrates from zero to the argument.
In particular \(I_1 P_*=I_\sigma P_*=0\).

Append the actual strict row \(I_\sigma D_8\) as
row nine (supported on the original eight rows).
It is literally truthful through size six.
On an arbitrary physical column \(V\), define
\[
 D_9 V=D_8 V_{\le8}+
    \frac{P_*}{P_*(\sigma)}
       \bigl(V_9-(D_8V_{\le8})(\sigma)\bigr).
\]
Every original through-five input has zero correction
because the appended row is truthful through six, so
\(D_9\) has exactly the required dense-five model.
At zero and one the correction polynomial is zero,
while its value at \(\sigma\) is one. At all three
contacts the physical evaluation equals the specified
unit row on **arbitrary** input. The two nonzero actual
integrator rows are unchanged since both correction
means vanish. Thus a raw stage with no suffix input
at any of the three contacts can literally merge
with its original physical row.

For a true size-six source \(h=g_t-D_8\Phi_{t,F_8}\),
the new discrepancy is
\[
                 h-\frac{P_*}{P_*(\sigma)}h(\sigma).
\]
The same holds for every eligible size-seven source
whose immediate children all have size at most five:
the additional actual stage, with all those child
primitives true, has its nominal derivative read.
The projection kills precisely the line of \(P_*\)
and maps into the subspace vanishing at \(\sigma\).
Thus size-six rank is two; the original combined
size-six and eligible size-seven space \(X(X-1)\mathcal P_4\)
maps onto \(X(X-1)(X-\sigma)\mathcal P_3\) of rank four.
This uses the prior bank's actual rooted spans, not
just a degree count. The direct replay checks both
ranks from the final literal matrix.

The two means descend unchanged through this projection.
They are independent if
\[
             \Lambda(g_1)^2\ne\Lambda(g_0)\Lambda(g_2).
\]
Indeed \(g_2-(\Lambda(g_2)/\Lambda(g_0))g_0\) has
zero \(I_1\) mean but nonzero \(I_\sigma\) mean under
this inequality. Also \(X(X-1)\) has nonzero \(I_1\)
mean, and subtracting a multiple of \(g_0\) puts it
in \(H\) without changing that mean. These two original
sources project to independent real mean vectors.

## Exact positive-contact instance and true ranks

Set \(\Theta=5/2\). The denominators and old bank pivots
are nonzero by exact evaluation in the builder.
At this value
\[
 v=5/3,\quad a=2/3,\quad b=4/5,\quad \omega=625/648,
 \qquad (\Lambda(g_0),\Lambda(g_1),\Lambda(g_2))
             =(1/27,2/27,32/405),\quad \sigma=2 .
\]
Correcting and then rescaling by \(1/2\) gives the
listed physical clocks \(0,1/2,1\). In these physical
units the decoder uses correction polynomial
\(X(2X-1)(10X^2-11X+2)\), with primitive
\(X^2(2X-1)^2(X-1)\). Thus both integrator identities
follow directly on arbitrary input. The literal bank
and decoder are in [literal.json](literal.json).

Write \(K=X(X-1)(2X-1)\). The new actual size-six
source space has the rational basis
\[
     K(9X-2),\qquad K(45X^2-150X+32).
\]
The means at \(1/2,1\), in these columns, are
\[
             \begin{pmatrix}1/320&0\\-3/20&7/4\end{pmatrix},
             \qquad \det=7/1280.
\]
In particular no nonzero true size-six source has
both contact means zero. This is different from the
original even-size-six bank's unavoidable
square-primitive source with both means zero.

The relative contact parameter genuinely moves: the
exact formula for \(\sigma(\Theta)\) has
\(\sigma'(5/2)=28/3\). All stated nonzero conditions
therefore hold on a real neighborhood, with the
relative ratio not constant. A common further nonzero
scale may place both nonzero forward contacts away from
the scalar reverse origin; for example scaling the
listed matrix by \(2/3\) gives contacts \(0,1/3,2/3\).
That dilation changes each clock and source by its
ordinary polynomial scaling and is not an additional
raw stage.

## Exact original replays

The literal construction pins and evaluates the prior
eight-row coefficient document, including every stored
pivot. The root-multiset and leaf-graft catalogues each
check all 17 true dense-five inputs, all 37 through-six
contact profiles, the independent original derivative
normalization, and all primitive and evaluation rows.
They verify actual eligible-size \(6,7,8\) counts
\(20,28,47\) and union ranks \(2,4,5\), all three
contact zeros on those sources, and 68 actual unary
parent contact identities. The whole forward rank
through five is eight, not nine; the new decoder on
the ninth raw coordinate is chosen by the displayed
genuine evaluation projection. The true strict rows
remain physically different.

Run, with Python 3 and SymPy for the last one:
\[
\begin{array}{ll}
\texttt{python3 -B build.py},&
\texttt{python3 -B profiles.py},\\
\texttt{python3 -B symbolic.py},&
\texttt{sha256sum -c MANIFEST.sha256}.
\end{array}
\]
Set \(\texttt{RK_RESEARCH_DIR}\) to the canonical
research directory if replaying outside the repository.
The checked logs are exact arithmetic, not a numerical
fit or a native Lean claim about an ordinary endpoint.
