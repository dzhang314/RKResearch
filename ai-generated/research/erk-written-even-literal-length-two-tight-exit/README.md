# A tight raw-debit exit for even literal length two

## Exact chart

Retain the [genuine even length-two forward chart](../erk-written-even-literal-length-two-forward/README.md)
over a characteristic-zero field, for \(q=6,\ldots,10\). Thus the
tableau is original, strict, of ordinary order \(2q\); \(C\) is its
diagonal clock, \(U\subset F_{q-2}\) is invariant and physically raw,
and the true flags are
\[
 F_{q-1}=U+\langle w,Cw\rangle,\qquad
 F_q=U+\langle w,Cw,C^2w\rangle,\qquad w\in F_{q-2},
\]
with independent marks modulo \(U\). There is a literal living
*physical last* coordinate \(t\), at \(c_t=1,\ e_t\in E_q\), and
its actual marker is \(P(c)=e_t+u+Q(C)w\), \(u\in U,\ \deg Q\le2\),
where \(P=XD,\ D=L_q'/[q(q+1)]\). As always grade is rooted size
minus one. Write \(o\) for the actual original origin.

In addition suppose exactly \(2q\) individual output weights are
nonzero, and the raw quotient count is **tight**:
\[
 z-\dim U=2+\mathbf 1_{b_o=0},\qquad
 z=\#\{i:b_i=0\}.
\]
This chart is impossible if the origin is living. If the origin is
raw, we also require first-adjoint alignment and
\[
                 s\le\dim E_{q+1}+(q-3)
\]
on the *original* width \(s\). Under those additional hypotheses
the raw-origin alternative is impossible as well.
A scope example is order fourteen, width 21, \(\dim F_7=7\),
raw original origin, fourteen living stages, first alignment,
and \(\dim E_8\ge17\), provided the genuine length-two flags and
literal-last marker are present. This is not an unrestricted
22-stage floor or a claim that those hypotheses hold at equality.

## 1. Individually paid pairs, not just a clock rule

The forward theorem gives \(Q=0\), each model opening, and the two
distinct genuine nonmodel head-only marks at \(1,(q+1)/(2q)\).
On the raw coordinate space \(G=\ker\operatorname{diag}(b)\),
let \(G_x\) be its physical clock fibre and \(U_x=U\cap G_x\).
Each marked \(G_x/U_x\) has positive dimension, and if \(o\) is
raw its physical axis adds a quotient at zero because every pure
vector vanishes at \(o\). Since the total raw quotient is tight,
each indicated quotient has dimension one and all others zero.
In particular **all original raw axes on the \(D\)-root fibres
belong to \(U\)**. If \(o\) is raw, \(U_0\) is precisely the
kernel of that physical coordinate on \(G_0\).

The actual ordinary rule is supported at \(0,1\) and the \(q-1\)
fixed \(D\)-roots. All \(q+1\) ordinary pooled scores are nonzero,
as in the forward proof. The only living unit row is \(t\),
since at a different unit row the raw marker has value \(1\).
Also \(w_t=0\). The first weighted head \(b_iw_i\) has vanishing
clock moments through degree \(q+1\): \(w\) is true grade \(q-2\).
Therefore every separate signed first head pool is zero by
Vandermonde on at most \(q+1\) labels.

Each genuine model opening has a nonzero head read modulo \(U\).
Its raw coordinates are individually in \(U\), so at each
\(D\)-root at least one actual living stage has \(b_iw_i\ne0\).
Its zero signed head pool requires at least two such living stages.
There are \(q-1\) such model roots, and the two endpoint scores
need at least one stage each. This exhausts the \(2q\) living
coordinates, giving precisely an interior pair at each \(D\)-root
and one living stage at each of \(0,1\). Both weighted reads in
each interior pair are nonzero. Their head values are different:
equal nonzero head values and a zero first head pool would give
zero ordinary score at that root. No sign of either weight is used.

## 2. The quadratic adjoint vanishes off physical zero

Write \(Y=I-C,\ N=A^{\mathsf T}\) and
\(h=2N(Yb)-Y^2b\). The actual reflected quadratic is paid on
\(E_{2q-3}\). For \(j=0,1\) write
\(H_j(x)=\sum_{c_i=x}h_iw_i^j\).
The marker, tested at each actual clock, gives
\(P(x)H_0(x)=P(x)H_1(x)=0\). Indeed the physical unit \(t\)
is killed by \(h\) thanks to its true \(e_t\in E_q\);
each localized \(u_x\) is in \(U\), and its product with \(w\)
has genuine grade at most \(2q-4\), also paid. The two families
of pools are thus supported on the \(q\) roots of \(P\).
For \(0\le k\le q-1\), both ordinary clock powers and
\(c^k w\) lie in the paid tree space, so both pools vanish at
every clock by Vandermonde. This uses the true grade \(q-2\)
of \(w\), not a reduced model vector.

At a fixed interior clock all raw \(h\) reads are zero
because its raw axes belong to \(U\). The two living \(h\)
reads there satisfy vanishing unweighted and \(w\)-weighted
sums, and their distinct head values just proved make both
reads zero. At either marked nonmodel raw fibre, its true
\(U_x\) has codimension one in \(G_x\), and the actual
marked vector \(M_xw\) spans the quotient. The \(h\)-functional
kills \(U_x\) and kills that vector by \(H_1(x)=0\).
Therefore all its raw reads are zero there. This remains
true at clock \(1\): its only living read is \(t\) with
\(h_t=0\). At any other nonmodel nonzero clock all raw axes
already belong to \(U\). Thus \(h\) can only remain at
numerical clock zero.

The quadratic \(h\) cannot vanish identically. The true
moment \(\sum (1-c_i)b_i=1/2\) is nonzero. At the greatest
original physical row \(m\) with \((1-c_m)b_m\ne0\),
strictness gives \(h_m=-(1-c_m)^2 b_m\ne0\).
If \(o\) is living, all raw zero peers lie in \(U\);
the unique living zero is \(o\), so its \(h\)-read
vanishes by \(H_0(0)=0\). This is already a contradiction,
without first alignment or the measured reverse cap.

## 3. Raw origin: two physical charges and exact low ranks

If \(o\) is raw, its literal read and the unique living
zero row \(j\) are the only possibly nonzero \(h\) positions.
Indeed \(U_0\) contains all other raw zero axes.
Consequently the greatest reflected living pivot \(m\)
from Section 2 is \(j\), \(h_j=-b_j\ne0\), \(h_o=b_j\).
Both occurrences are actual and no other numerical-zero
raw peer is merged into the origin.

Use the original reflected pair-seed and all-monomial flags
\(\operatorname{back}_k,\operatorname{primitiveBack}_k\).
In the aligned measured room, both at \(k=q-3\) kill
\(E_{q+1}\) by the exact grade budget \(q+1+(q-3)+2=2q\).
The paid lower rank of the pair flag is \(q-3\) because
its initial seed is zero. The room guard makes the
annihilator have dimension at most \(q-3\), so both
flags match it. The same paid lower rank from zero and
the monomial-flag rank increase up to \(q-3\) then make
both flags have exact rank \(k\), and equal, for every
\(0\le k\le q-3\). In particular \(1,2,3\) are available.
The usual paid two-step gain for a clock-invariant second
reverse band conflicts with that exact third rank
(the gain needs at most ordinary order twelve).
Thus the second band is not clock invariant.

Put \(d=h/2,\ g=Nd\), and let \(y_i=1-c_i\).
The support of \(d\) has \(y=1\), so the exact second room
is \(\langle d,g\rangle\) and its clock escape gives the
exact third \(\langle d,g,Yg\rangle\).
The true normalized primitive defects
\(N(Y^k b)-Y^{k+1}b/(k+1)\) for \(k=1,2,3\)
belong to these flags by the actual all-monomial equality.
At the physical pivot \(j\), \(d_j=-b_j/2\ne0\) and
\(g_j=Ng_j=0\) by strictness and the genuine tail support.
Thus the literal cubic coefficient on \(d\) is \(2/3\),
the quartic one \(1/2\), and the coefficient on \(d\)
in \(Ng\) is zero. These are the same true low rows as
in the [native localized calculation](../erk-native-actual-localized-low-reverse-rows/README.md),
but only the listed rank and support facts are used here;
no width-specific grade-seven annihilator is assumed.
Equivalently on the merged rows \(H=Yb+2d,\ G'=g\) there
are the four comparisons
\[
 \begin{split}
 NH &= YH/2+2G',\\
 N(YH)&=Y^2H/3+\beta G',\\
 N(Y^2H)&=Y^3H/4+(\gamma+\delta Y)G',\\
 NG'&=(\epsilon+\zeta Y)G'
 \end{split}
\]
for scalar coefficients. The equalities follow by \(Yd=d\);
no fourth reverse rank or independent reversed tableau is used.

## 4. The strict prefix cannot open three model clocks

Measure the original reversed physical chronology strictly
before \(o\), its last position. The only possible nonzero
\(H\) labels in this prefix are the reflected \(D\)-roots:
at \(j\) the compensation is \(b_j+2d_j=0\), at all other
numerical-zero rows in the prefix it is zero, and at reflected
zero it is zero. The fixed \(D\)-roots are reflection-invariant
by \(D(1-X)=(-1)^{q+1}D(X)\).
Every interior living pair gives a genuine nonzero \(H_i=y_i b_i\).
Thus there are \(q-1\ge5\) distinct active labels in the prefix.

The exact split-prime replay below proves that no two \(D\)-roots
(even allowing the same one in the check) are in ratio two, in
every characteristic-zero splitting field. Therefore the only
potential doubled-repeat guard in the
[native four-row two-node proof](../erk-native-reverse-two-node-prefix/README.md)
is empty on this strict original prefix. Its hypothesis of at
least three active labels is met, and its conclusion is a
contradiction. No silence is assumed at the excluded physical
origin, and no ordering of the numerical clocks is used.

The supplied replay uses the full simple split primes of the
forward theorem and checks the product of every ordered
\(v-2u\) across its reduced root set, including diagonals.
All are nonzero. The degree and unit guards are verified again,
so the test transfers to the rational splitting field and from
there to every characteristic-zero extension.
