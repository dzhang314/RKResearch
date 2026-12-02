# Real DIRK14 disjoint local quartic: the literal unmatched escape budget

**Scoped addendum.** Use the real width-19, order-14 literal-terminal
\(C(2)\) full-\(E_{11}\) \(M_5\) disjoint local short-fourth branch of the
[forward refund packet](../dirk14-m5-disjoint-local-short-fourth/README.md).
Here \(L=1,\ v=w,\ \deg P=4,\ M_4\ne U_r\); the ordinary head \(bw\)
is invariant, the terminal remainder is nonzero, and exactly eight
head, eight clean and one mask classes occur. This addendum prices
the actual unmatched grade-nine correction. It leaves that correction
possible, and does not dispose of any unmentioned chart.

## 1. Actual class residues and the clean escape axis

Let \(K\) be the monic eight-head hull. The already paid remainder
now has \(\Delta=G+SP=T K\) with a **constant** \(T\ne0\).
The quartic \(P\) cannot share a root with \(G\): the remainder
would make that root an actual head, forbidden because the
single active head amplitude is \(w=P\). The exact transform
from the forward refund packet is therefore
\[
 {\cal C}_q(X)=\frac{\eta}{P(X)K(X)}-
                    \frac{\eta T}{P(X)G(X)},\qquad \eta\ne0 .
\]
At any head class \(\xi\), the true \(qw\)-pool gives its class
\(q\)-sum \(\eta/[P(\xi)K'(\xi)]\ne0\). At a numerical root
shared by \(K,G\), that is exactly the residue of the first term,
even though the same clock also has a different clean class.
The mask has \(q\)-sum zero; the literal terminal also has \(q_s=0\).
Consequently at **every** clean \(G\)-root \(r\), the class \(q\)-sum
is \(-\eta T/[P(r)G'(r)]\ne0\), after subtracting any actual head
class at that clock. In total there are 15 \(q\)-live physical
classes, with at most two such classes at any numerical label.

The ordinary \(bw,bH\in M_4\cap U_r=\mathbb R d\) (the latter lies
already in \(M_3\)). Their physical supports are disjoint and, if
nonzero, are each proportional to the same local covector \(d\).
On every nonclean class the head or mask amplitude is constant
and nonzero. It follows that the restriction of \(b\) to **all**
nonclean rows is in \(\mathbb R d\): if \(bw\) is nonzero, locality
puts all its support in the unique head class at the clock of \(d\)
and its one amplitude can be divided out; if \(bH\) is nonzero,
it is exactly \(b\) on the mask. They cannot both be nonzero.

Take the insertion \(\widehat\beta\) at the earliest *literal clean*
representative of every fixed label, as in the refund proof. Let
\(a,b_2,c_3\) again be its first three proper clean clock debuts,
\(\Theta=P(c)-w-P(\tau)H\), \(R=C(C-a)(C-b_2)\Theta\), and
\(f=K_A R\in F_9\). The known refund gate requires a clock
\(\sigma\in\{0,a,b_2,c_3\}\) with a nonzero signed correction.
In fact one may take its independent second axis to be exactly
\[
       e=(b_{\rm clean}-\widehat\beta)|_{c=\sigma}.
\]
Indeed \(b_{\rm clean}\) means the restriction to literal clean rows;
the omitted nonclean covector is in \(\mathbb R d\).
The difference is in \(U_r\), and so is its local restriction.
The grade-nine correction at \(\sigma\) is precisely \(e(f)\ne0\);
since \(d(f)=0\), this choice is independent of \(d\). It is supported
on one repeated *clean* class, not merely on its numerical block.
Apart from the first clean representative, its entries are the
original ordinary physical weights.

The last support row of this \(e\) occurs **strictly after** the
third proper clean debut: here and throughout,
"third" means third in the actual physical stage order, not sorted
by clock value. Indeed \(f\) is zero on the full strict prefix.
For \(\sigma\ne c_3\) any nonzero contribution must occur later
by the label. For \(\sigma=c_3\) a nonzero class-sum-zero \(e\)
has at least two support rows in this very clean class, so its last
occurrence is later than that class debut. Thus a raw nonzero
ordinary clean-copy weight is really needed late, not just an
unweighted repeat or cancellation among pooled labels.

## 2. The actual two leading reverse grades supply the leak

Use \(A^*\) for the literal transpose on column covectors in forward
indexing; the matrix is upper triangular in that indexing (or lower
triangular after reflecting chronology). The grade advances and
literal \(Ae_s=0\) give exact representations
\[
 A^*e=u+q(\gamma_0+\gamma_1 c+\gamma_2 c^2)\in M_6,\qquad
 A^*(C^2q)=u'+q B_3(c)\in M_7^0,
\]
where \(u,u'\in U_r,\ \deg B_3\le3\). Write
\(\delta=[x^3]B_3\). Since \(e\) is local and \(A R\in E_8\),
\(e(C A R)=\sigma e(A R)=0\). In \(A^*e\) all but its top
\(\gamma_2 C^2q\) annihilate \(E_8\) exactly, and
\(CR+AR\in E_8\). In \(A^*(C^2q)\) all but its top
\(\delta C^3q\) annihilate \(R\in E_7\). Consequently
\[
 e(K_A R)=-\gamma_2(1+\delta)\, (C^3q)(R)
          =\frac{\eta T}{\operatorname{lc}(G)}\gamma_2(1+\delta).
\]
The final equality uses the literal clean contrast: the sum on the
seven simple roots of \(G\) is
\(-\eta T\sum_r r^4(r-a)(r-b_2)/G'(r)\), the leading divided
difference of a monic polynomial of degree six. The literal terminal,
head and mask terms are all zero. This is a genuine two-grade escape:
necessarily \(\gamma_2\ne0\) and \(\delta\ne-1\). Neither coefficient
is assumed from a numerical frame; both arise by advancing actual
reverse covectors. The value is independent of \(a,b_2\) among the
monic cubic multipliers once \(\Theta\) has been normalized.

## 3. What the upper-triangular transpose requires of the late rows

The actual \(d\) is supported at one clock. The
[second weighted reverse debut](../dirk14-local-reverse-cubic-second-debut/README.md)
implies \(A^*d\) has a nonzero \(q\)-coefficient in
\(M_4\subset U_r+\mathbb Rq\). Otherwise it would lie in \(\mathbb R d\);
the genuine \(Nd-(s/2)d\) at the second distinct nonzero weighted reverse
label contradicts that. The lemma applies to the original physical
weights (the positive fixed ordinary pools alone ensure distinct
nonzero weighted reflected labels); it is not a claim about projected
weights at a silent class.

Let \(j_d\) be the last forward physical row in the support of \(d\).
The upper-triangular transpose is zero beyond \(j_d\) on this input.
Any \(q\)-live class wholly afterward would give a nonzero class sum
of \(A^*d\), because its \(U_r\) part has zero class sums and the
coefficient of \(q\) is nonzero. Therefore all 15 \(q\)-live classes
have already debuted by \(j_d\). This support row itself cannot be a
first representative, since \(d\) has zero sum in each class and
\(j_d\) is its last nonzero entry. The mask debut is earlier too:
its nonzero clock precedes the first proper clean. There are thus
at least 16 physical rows strictly before \(j_d\), while the
literal terminal is after it. In **one-based** indexing,
\(j_d\) is row 17 or 18. It is also exactly the first raw nonzero
weighted nonzero-clock reverse pivot: \(d\) is zero before that
pivot in reverse order and its true value at that pivot is
\(b_i(1-c_i)^3/6\ne0\).

Likewise, if a \(q\)-live class is wholly after the last forward
support row \(j_e\), its clock must be a root of
\(\gamma_0+\gamma_1x+\gamma_2x^2\) by the actual class sum of \(A^*e\).
There are at most two such numerical clocks, with at most two
\(q\)-live classes each. Thus at least eleven of the \(q\)-live
classes have debuted before \(j_e\); this is again not a first
representative. The mask debut is earlier since at least four of
the proper \(q\)-live clean clocks have debuted. In one-based
indexing \(j_e\ge13\), in addition to being strictly after the
third proper clean debut. If no head and clean clock coincide, the
bound improves to \(j_e\ge15\). These counts do not infer that
\(A^*\) preserves a folded numerical tableau.

## Replay

~~~sh
lean -j1 EscapeBudget.lean
sha256sum -c SHA256SUMS
~~~

The module checks the exact scalar flux identity and the arithmetic
position cap. Cauchy residues, chronology and flag payments are
mathematical, with previously frozen exact checks in the linked
forward packet. No new unrestricted lower bound or native full
chart theorem is claimed.
