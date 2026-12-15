# Three triangular rank gains at grade eighteen

**Written theorem, independently audited; not Lean-certified.** Let \(F_j\)
be either word residual filtration of a lower triangular Runge–Kutta
method satisfying the word conditions through order \(p\). Over a field
with \(p!\ne0\),
\[
    \dim F_{j+1}-\dim F_j\ge3
        \qquad(p\ge34,\quad 17\le j\le p-17).
\]
Thus the third threshold is \(d_3=18\). This improves the two-sided stage
floor for every nonzero commutative unital ring, by residue-field descent.
No physical endpoint, sign, or nonsingular diagonal is assumed. The
thresholds for the fourth and higher gains are unchanged.

The proof uses the same two intervals as the
[higher-gain argument](DIRK-HIGHER-GAIN.md).
Here two dimensions can be missing from their expected sizes: in that
case a rational transfer can attain the allowed degree growth rather
than exceeding it. We show it cannot then accommodate the independent
actual columns. The only exception to the usual interval geometry is a
two-row first interval that does not yet detect both errors.
The shared two-slack argument handles it without changing the
input identities or either endpoint of the paid range.

## 1. The compressed bank and its intervals

Apply the [isolated-origin compression](DIRK-LINEAR-WORD-BOUND.md#one-rank-step-with-no-physical-endpoint-assumption)
with \(N=18\), retaining the virtual origin and 17 physical coordinates.
The shifted Cauchy matrix for the 17 positive powers is paired through
opposite grade 16, using \(j+16\le p-1\) and denominators at most 34.
Power 18 is used only for the two advances, through grade \(j+1\).
If the gain is at most two, the compressed data are a diagonal \(X\),
a lower triangular \(B\), an error space \(W\) of dimension at most
two, and a basis \(\mathbf p_1,\ldots,\mathbf p_{17}\) with
\[
 \mathbf p_1\in\operatorname{im} X+W,\quad
 \mathbf p_{a+1}-X\mathbf p_a\in W\ (1\le a<17),\quad
 (a+1)B\mathbf p_a-X\mathbf p_a\in W\ (1\le a\le17).
 \tag{1}
\]
There is no paid physical \(\mathbf p_0\). Neither (1) nor the arguments
below require the virtual column of the compressed primitive to be zero.
On a clock fiber the inputs lie in the span of the first input and
the restricted errors; a nonzero clock occurs at most three times, and
zero at most twice. The first physical row must see \(W\): otherwise
it is either zero on all the inputs or the first two inputs demand
different primitive ratios at its proper clock.

Use \(i\) for a physical prefix and subscript \(i\) for restriction
to it. Let \(P_i\) have full row rank and kernel \(W_i\), and set
\(T_i=P_iX_i,\ D_i=P_iB_i\). Both have full row rank by (1):
a row killing \(T_i\) kills all inputs, and the primitive equations give
the same for \(D_i\). We say the prefix detects the errors if the map
\(W\to W_i\) is injective, and detects them by the primitive if also
\(D_i|_{W_i}\) is injective. Once earned, these properties persist by
zero extension of the annihilating rows.

Use the flag \((L_a,f_a,\kappa_a,d_a,S)\) of the
[anchored rank estimate](ANCHORED-CHRONOLOGICAL-RANK.md).
The old threshold excludes \(\dim W<2\); hence \(\kappa_{18}=15\).
The five positive levels have interval caps \(2,4,4,2,0\) and their
entries cost at most five further units. The total cap is 17, so
there are exactly two units of slack. Both central levels \(f=2,3\)
occur. Their deficits sum to at most two. Put \(s=\dim S\) on an
interval of cuts \(a\le c\). The internal split
\((s-d_a,d_c-s)\) satisfies \(d_c-s\le s-d_a\le2\). Thus an
interval of gain 4, 3 or 2 has the following possibilities:
\[
\begin{array}{c|c|c}
\text{gain}&\text{internal split}&
   \text{primitive block when physical length equals gain}\\ \hline
4&(2,2)&\text{two distinct clock pairs, one arrow in each}\\
3&(2,1)&\text{rank one and square zero, preserving clock fibers}\\
2&(2,0)&\text{zero block}\\
2&(1,1)&\text{one clock pair with one nonzero arrow}.
\end{array}
\tag{2}
\]
Indeed the row-image inclusion for \(U|_L\) and row-kernel inclusion
for \(V|_L\) from the anchored estimate give dimensions \(d_c-s\)
and \(s-d_a\), which exhaust the block. The fiberwise half-dimension
bound is saturated. At length four this gives two pairs, since no
fiber has size four. At length three, if its clocks do not all
coincide, the pair supplies the image line and one kernel direction;
it cannot supply another direction in the row kernel. The invariant
row kernel therefore includes the singleton row. This gives
clock preservation also in that case.

For clarity about the prefix ranks, the physical restrictions of
\(L_a\cap C\) are the row space of \(D_{a-1}\). Its source rows in
\(R=(W+\langle h_0\rangle)^\perp\) are exactly the physical
\(W\)-annihilators completed by a virtual entry to kill \(h_0\).
The virtual entry does not contribute to the physical primitive
image by triangularity. The error-reading rank of those rows is
\(f_a-(d_a-\kappa_a)\), since \(E=C\cap W^\perp\).
Also \(\kappa_a=a-1-\dim W_{a-1}\).

Call the first and second central intervals \(I,J\). If the first
split starts with 2, \(\dim(S\cap E)=s-f_a=d_a\le\kappa_a\).
Thus \(L_a\subset C\), and the prefix of length \(b=a-1\le6\)
detects both errors by the primitive. From there physical interval
lengths are their \(\kappa\)-gains, with one intervening row. Their
end is at \(\ell\le15\), decreased by each unit of central deficit.
If the first split is \((1,1)\), all slack is spent there. The second
start has \(f=3,\ \kappa=7,\ s-d_a=2\), so \(d_a-\kappa_a\le1\).
It detects both errors by the primitive at physical row 9, and \(J\)
is full on rows 10–13. The first start has \(\kappa=4\) and
\(d_a-\kappa_a\le1\), so it occurs at row 5 or 6. In the former
case the visible rank is one. In the latter it is two throughout
the first interval (rows 7,8); the primitive rank there is one or
two, since \(d_a-\kappa_a\) is constant on a plateau.

At the end of any block with first split coordinate two, its
two-dimensional column kernel extends by earlier zeros to all of
\(\ker D_i\) at that end. This follows from (2), full row rank of
\(D_i\), and detection of \(W\) there. This kernel is \(X_i\)-invariant.
In the both-full case with \(\ell=15\), crop the last row of \(J\):
it is the later row of a pair. The resulting three-row block has
rank one and an invariant two-dimensional kernel, again the entire
\(\ker D_i\) on the prefix. No claim about a new physical stage is
involved.

## 2. Use the shared transfer

Apply the [common entrance](DIRK-TWO-SLACK-TRANSFER.md#common-entrance)
to the blocks above. The only all-dead end, a final split \((2,0)\)
at two zero clocks, is excluded there by counting singular samples.
The degree comparison uses the both-full crop to \(\ell=14\);
the two-short and second-deficient scalar profiles have
\(b=6,\ell=13\), and the first-deficient profile has \(b=9,\ell=13\).

The [supported allocation reduction](DIRK-SUPPORTED-TWO-SLACK.md)
eliminates the mixed, two-short, and second-deficient cases.
In the remaining first-deficient case the preceding level \(f=1\)
is saturated: \(\kappa=1\) to \(3\), with split \((1,1)\).
The [preceding-plateau proof](DIRK-ALL-FIRST-DEFICIENT.md)
shortens this to one arrow. Its two-leading-term argument applies
before assuming a scalar line, and the resulting earlier error
line admits only the shared linear multiplier. The same
[scalar sample obstruction](DIRK-TWO-SLACK-TRANSFER.md#the-shared-scalar-obstruction)
then applies. This replaces the separate quadratic-multiplier
and rank-two analyses.

[Earlier expanded proof](https://github.com/dzhang314/RKResearch/blob/0fb4f1030ad4203bb286282fedb5dfc6b2157e37/ai-generated/research/DIRK-THIRD-GAIN-18.md).

## Consequence for the stage floor

Use \(d_1=3,\ d_2=6,\ d_3=18,\ d_k=2k^2+k-2\) for \(k\ge4\)
in the [balanced count](DIRK-LINEAR-WORD-BOUND.md#count-the-same-residual-layers-from-both-ends),
with the earlier grade-six treatment unchanged. The local result
applies at orders 34 and 35, but only enters the balanced
floor at order 36. Replacing 19 by 18 adds one at order 36,
two at every order at least 37, and zero at smaller orders.
The [exact arithmetic replay](dirk-higher-rank-count.py) gives:
\[
\begin{array}{c|rrrrrrrr}
p&34&35&36&37&38&70&128&256\\ \hline
\text{prior word floor}&70&73&75&78&81&196&480&1340\\
\text{new word floor}&70&73&76&80&83&198&482&1342
\end{array}
\]
This is a word-only bound; ordinary rooted order implies those
conditions. For a method over a nonzero commutative unital
ring the cleared tall condition makes \(p!\) a unit. After
reducing the same-width tableau modulo a maximal ideal the
field has characteristic zero or \(>p\), which pays all
sample integers, shifted Cauchy denominators and polynomial
comparisons above. No ordered-field structure or positivity
is used.
