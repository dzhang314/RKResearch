# Exact order-twelve DIRK in 18 stages over the factorial localization

The [literal 18-stage tableau](tableau18.json) has exact order twelve over **every nonzero commutative ring inverting 12!**. A single tableau works over the whole class, rather than choosing a different tableau at each local ring. This improves the previous uniform upper bound from 19 to 18. The real optimum remains 15.

## Why the construction saves a row

Start with the order-six Boole DIRK bank and append its exact output as a sixth physical stage. It is already pure through rooted-tree size seven: every stage elementary weight there agrees with the corresponding exact scalar monomial. A seventh dirty row at normalized clock $-1$, with cubic amplitude $-1/12$, allows two further pure copies at normalized clocks $3/2,2$. The nine old stages, after scaling by $1/3$, have integrated decoder copies at $1/3,1/2,2/3$. The first one is the appended Boole row. The two old stages at $1/3$ are distinct physical rows; only the pure integrated one is used as a redirect target.

All 85 actual old rooted-tree weight vectors through size seven are checked directly. Each size-seven residual polynomial is in

$$
 X(X-1/3)(X-1/2)(X-2/3)\,P_{\le 2},
$$

where $P_{\le 2}$ denotes polynomials of degree at most two. This is a subspace of the size-seven residual band already handled by the [19-stage reverse fit](../dirk12-nineteen-factorial-paired/README.md). No Jacobi injection is needed. The forward suffix starts with three exact integrated copies up to literal copy-coordinate differences. Redirect those three physical suffix rows to the old copies and add their weights there. The final tableau is lower triangular, with $9+12-3=18$ stages. Two diagonal entries are $0,1/24$, so this is ordinary DIRK, not strict SDIRK.

## Ring scope and exact order

The common denominator of matrix and weights is

$$
 D=1656978403786675200000=2^{13}\cdot3^{10}\cdot5^5\cdot7^7\cdot11^3 .
$$

It divides $(12!)^7$. Two independent integer enumerations check all **7,813 rooted-tree order conditions** through order twelve on the literal folded tableau. These integer identities carry to any target ring upon sending $D$ to a unit. No field, order structure, or reducedness is required.

The normalized order-thirteen bush and mixed defects are $496733/139676866560$ and $-485825/27935373312$. Both denominators divide $D^{13}$; the integer identity

$$
 -208128\cdot496733-212801\cdot(-485825)=1
$$

means their numerators cannot both be zero in a nonzero target ring. Hence the method has exact order twelve in every ring in scope, not just over the rationals.

## Reproduce

From this directory, run:

~~~sh
python3 -B splice18.py /tmp/tableau18-rebuilt.json
cmp tableau18.json /tmp/tableau18-rebuilt.json
python3 -B root_tuple_replay.py tableau18.json
python3 -B root_partition_replay.py tableau18.json
sha256sum -c sources.sha256
~~~

The [end-to-end native Lean proof](NATIVE.md) checks the literal tableau, including exact order and genuine diagonal implicitness, on pinned Lean/Mathlib 4.36.0. The standalone arithmetic also checks on all four target Lean releases.
