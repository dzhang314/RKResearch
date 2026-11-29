# Sharp terminal-row rigidity of the 13-stage DIRK11 family

Fix any admissible member $A=A_T,\mathbf b$ of the
[free-clock K3 family](../dirk11-thirteen-free-dirty-clock/) over a
characteristic-zero field containing its coefficients. Keep its first
12 physical rows and all weights fixed. Then **order ten already forces
the entire thirteenth row**. At order nine there is precisely a line of
possible rows; except for the original point all give exact order nine.
This removes the apparent freedom in the original builder's choice of a
terminal $D(1)$ column. No claim of uniqueness of the other twelve
rows, or of classification of every K3 tableau, is made here.

## The exact span of actual rooted stage columns

Write $W_m=\operatorname{span}\{\boldsymbol\Phi(t): |t|\le m\}$
for the span of the **ordinary unnormalized** rooted stage columns.
Using $\mathbf c=A\mathbf1$, the successive ranks at $m=1,\ldots,9$ are
$$1,\ 2,\ 3,\ 5,\ 7,\ 9,\ 11,\ 12,\ 13.$$
In particular
$$W_7=\ker(\mathbf g^{\mathsf T})\cap
       \ker((\mathbf g\odot\mathbf c)^{\mathsf T}),\qquad
  W_8=\ker(\mathbf g^{\mathsf T}),\qquad W_9=F^{13}.$$
Here $\mathbf g$ is the *dual* reverse-moment vector in physical indexing,
not the primal cubic error; $\odot$ denotes coordinatewise multiplication.

**Lower bounds.** The seven weighted clocks are mutually distinct. Thus
the clock powers $\mathbf1,\mathbf c,\ldots,\mathbf c^{m-1}$
(for $m\le7$) are independent on those stages; each is a bush column.
The low primitive
$\mathbf E_3=3A\mathbf c^2-\mathbf c^3=(\gamma T)^3\mathbf e/2$
implies $\mathbf e\in W_4$, where $\mathbf e$ is the dirty unit vector.
The normalized ghost vector has
$A_T\mathbf e=\gamma T\mathbf e/2+\gamma\lambda(T)\mathbf q$;
all factors of $\gamma\lambda(T)$ are live. Extension raises
the order by one, so $\mathbf q\in W_5$. Grafting another leaf at
the root multiplies a stage vector by $\mathbf c$, hence
$\mathbf q\odot\mathbf c^j\in W_{5+j}$. On the five ghosts,
$\mathbf q$ is nonzero at every entry and their five clocks are
distinct. The first $k\le5$ such vectors have independent restrictions
by a Vandermonde. They are disjoint from $\mathbf e$; all six vectors
vanish on the seven weighted stages. Together with the pure clock
powers this yields every displayed lower bound. No comparison of
the moving dirty clock with any other stage clock is needed.

**Upper bounds.** For $m\le6$, the [rooted flag identity](../dirk11-thirteen-k3-short-flag/REAL-ORDER11.md)
puts all stage columns into
$\operatorname{span}\{\mathbf c^j:0\le j<m\}+D_{m-1}$:
multiply by the unit forest factorial, then use the nested bands.
The dimensions of $D_0,\ldots,D_5$ are $0,0,0,1,2,3$. This matches
the lower ranks through six. For $m=7,8$, the eight exact moment reads
give $\mathbf g^{\mathsf T}\mathbf c^j=0$ for $0\le j\le7$. They
remain valid at all $T$ since $g_d=0$. The same $\mathbf g$ read
vanishes on $D_j$ for $j\le7$. Thus $\mathbf g$ annihilates $W_8$.
At $m=7$, $\mathbf g\odot\mathbf c$ annihilates $W_7$ as well:
away from the dirty coordinate $\mathbf c=\mathbf 1-z\mathbf X$,
so this follows from the moment reads in $1,X$ through grade six.
The two rows are independent on the ghosts. This supplies upper ranks
11 and 12 at orders seven and eight. The independent 13 columns at
order nine then settle the full rank.

## Exactly which last rows survive each order?

Let $u$ be the terminal coordinate vector and change just the last
row, $A'=A+u\ell^{\mathsf T}$. For $2\le p\le11$,
$$
 (A',\mathbf b)\text{ has order at least }p
 \quad\Longleftrightarrow\quad
 \ell^{\mathsf T} W_{p-1}=0.
$$
The forward implication does not assume the two schemes have the
same terminal stage values. For every tree the other twelve
components agree by lower triangularity and induction. If both
tableaux have order at least $p$, their outputs agree through that
order, and $b_{13}\ne0$ forces their terminal stage columns to agree
too. Applying this to the extension of each $|t|\le p-1$ gives
$\ell^{\mathsf T}\boldsymbol\Phi(t)=0$. Conversely, if these reads
vanish, induction on root children shows the two full stage columns
agree through order $p$: each occurrence of an $A$ action on a child
of order at most $p-1$ is unchanged. Hence all the required weighted
outputs agree.

The dimensions of the admissible last-row variations for target orders
$2,\ldots,11$ are therefore $12,11,10,8,6,4,2,1,0,0$. At order eight they
are precisely the span of $\mathbf g$ and $\mathbf g\odot\mathbf c$;
at order nine only $\ell=\theta\mathbf g$ remains. That line leaves
all stage columns (and outputs) through nine unchanged. The uniform
order-ten witness is the extension of the nine-vertex bush
with eight leaves: its factorial is $90$, and its normalized output
changes by
$$ 90 b_{13}\theta\,\mathbf g^{\mathsf T}\mathbf c^8 .$$
At the pinned 331 place this coefficient at $\theta=1$ is **93** in
the raw weighted-adjoint normalization of $\mathbf g$ used by
[the replay](audit.py). It is thus nonzero over the exact field.
It is constant in $T$ because $g_d=0$. The same direct check gives a
unit at every one of the ten split primes; see [receipt.txt](receipt.txt).
In particular even over their nonzero coefficient algebras, a nonzero
$\theta$ on this line spoils order ten by that same unit obstruction.

## Replay

    python3 -B audit.py

Independent multiset-of-children enumeration computes all native rooted
stage columns up through order ten. At three parameter choices per prime,
including a permitted clock collision, it checks the actual ranks, the
unchanged columns through nine after adding the raw dual row, and the
explicit order-ten defect. These thirty checks only verify the finite
specializations; the uniform span and rigidity conclusions use the
algebra above.
