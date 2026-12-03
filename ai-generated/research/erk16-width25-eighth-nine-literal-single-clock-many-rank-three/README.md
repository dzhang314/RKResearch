# The many-label literal rank-three graph has a single fifteen-seed residual

Let an original strictly explicit width-25 tableau have ordinary
rooted order sixteen in characteristic zero or characteristic
\(103\). Use rooted grades (size minus one), \(c=A\mathbf1\),
\(y=1-c\), diagonal reflected clock \(Y\), \(N=A^{\mathsf T}\),
\(s=Nb-yb\), and \(d=2N(yb)-y^2b\). Assume
\[
         f_8=9,\quad s=0,\quad e_t\in E_8,\quad\dim L_6=6 .
\]
Let \(m\) count physical \(d_i\ne0\) rows and \(n\ge8\) their
distinct numerical seed labels. Write
\[
 L_6=D_6=dK[Y]_{\le5}(y),\quad E_8^\perp=D_6+K\ell,
 \quad S_0=\{i:d_i=0\},\quad J=\{i\in S_0:y_i b_i\ne0\}.
\]
Suppose \(M=\operatorname{supp}(\ell|_{S_0})\) is nonempty
and wholly in \(J\) at one reflected clock \(\xi\).
On the original \(F_5\) suppose the degree-five first-fit
space \(dw=dQ_w(y)\) has rank three and that the actual
offseed read \(\lambda(w)\), defined by
\((bw)|_{S_0}=\lambda(w)\ell|_{S_0}\), is nonzero and is
determined by \(Q_w\).

Then necessarily
\[
                  n=m=15,\qquad |M|=1,\qquad h=2,
\]
where \(h\) counts the original nonorigin, nonterminal,
zero-seed, \(yb\)-zero rows. In particular **all** the
rank-three graphs with \(8\le n\le14\) or \(n\ge16\)
are excluded, as are \(n=15\) graphs with \(m\ge16\).
This is a rank-three cap with an arithmetic exclusion
of its saturated branch, not an exclusion of all
many-label graphs or any rank-two graphs.

## 1. The actual zero-extra-read pair gives at least five contrast labels

The [backward census](../erk16-width25-eighth-nine-backward-census/README.md)
gives the literal \(b_t\ne0,\ y_t=d_t=0\) and the displayed
rank-six band. The literal jump and two actual clock steps
give \(f_5=5,\ f_6=6,\ f_7=7,\ F_6=F_5+YF_5,\
F_7=F_6+YF_6\), as in the first section of the
[seven-label rank-three proof](../erk16-width25-eighth-nine-literal-single-clock-graph-three/README.md).
Only the presence of at least seven distinct seed labels
is needed in that section's marked algebra, as follows.
The actual \(dw\) on \(F_5\) is paid in \(E_8^\perp\)
and is seed-supported, hence in \(D_6\). On \(F_6\) the
seed space is the sum of the degree-five polynomial
space \(\mathcal Q\) and its \(Y\)-mark, separated through
degree six. The highest degree goes up, and the pure
rank goes up only one, so the seed rank goes up exactly
one. It follows that marks below the highest degree
lie in \(\mathcal Q\), giving the consecutive basis
\(Q_0,YQ_0,Y^2Q_0\) with \(\deg Q_0\le3\).
The augmented seed-and-\(\lambda\) trace is still a
graph on \(F_6\) by the same one-rank step, and its mark
multiplies \(\lambda\) by \(\xi\). Thus
\(\lambda(Q_0R)=\lambda(Q_0)R(\xi)\) for \(\deg R\le2\).

In particular \(Q=(Y-\xi)Q_0\) and \(YQ\) have actual
\(F_5\) lifts with zero \(\lambda\). Their two \(yb,y^2b\)
products are seed-supported in \(E_8^\perp\) and so in
\(D_6\). Comparing through degree six on the original
seed labels gives ordinary partners \(P,YP\) with
\(\deg P\le3\) and
\[
            V=ybQ(y)-dP(y),\qquad \deg Q\le4 .
\]
The nonzero polynomial \(Q\) has at least one true
seed read, by evaluation on at least eight labels.
The vector \(V\) is supported in \(J\) and vanishes on
\(M\), since \(Q(\xi)=0\).

At every physical zero-seed site, the rank-six band
pays the true reverse primitive
\[
            (N(R(y)V))_i=b_i I_{0,y_i}(Y R Q)
                                      \qquad(\deg R\le1).
\]
Indeed \(N(b Y RQ)-b I_{0,y}(Y RQ)\in L_6\) since
\(\deg(Y RQ)\le6\), and \(N(d\,RP)\in L_6\) since
\(\deg(RP)\le4\), by the
[paid actual reverse budget](../erk16-paid-physical-weak-ingress/README.md)
and the flag recursion. The ordinary contrast
moments \(\sum_i V_i R(y_i)=I_{0,1}(YQR)\) pay
through degree ten in \(R\), since the two orders
are \(\deg Q+10+2\le16,\ \deg P+10+3\le16\).
Here \(I\) denotes formal coefficientwise integration.

If the contrast hull \(Z\) had degree at most three,
the hull times powers through degree seven would
kill \(QZ\) by the paid \(Y\)-weighted Cauchy Gram.
At degree four, its seven hull moments and the two
reverse primitives at the physically last contrast
(\(R=1,Y\)) are the
[paid low-degree weak four](../erk16-paid-low-degree-weak-ports/README.md)
when \(\deg Q\le3\). At degree four in \(Q\), the
additional primitive at the latest contrast of a
different clock (mask \(R=Y-a\) for the last clock
\(a\)) gives the
[paid quartic weak four](../erk16-paid-weak-four-quartic-second-stop/README.md).
All later repeats of \(a\) are killed by that mask.
These tests require only the just-verified moment
and reverse laws; the stop clocks are nonzero, and
\(Q\) is nonzero at each true contrast. Thus there
are at least five distinct numerical contrast labels.

## 2. Physical saturation leaves precisely the stated residual

Let \(o,t\) be the actual first and last physical rows,
and \(G=S_0\setminus(J\cup\{o,t\})\), \(h=|G|\).
The first-fit kernel on \(F_5\) has dimension two
and zero \(\lambda\); hence it has zero seed and \(J\)
reads, zero origin read and zero \(b\)-mass. The
compensated carrier on \(G\cup\{t\}\) has rank \(h\)
because \(b_t\ne0\), so \(h\ge2\).
The origin is not in \(M\), since a nonzero actual
offseed read there would contradict pure anchoring.

Writing \(v_{\rm phys}=|\operatorname{supp}V|\), the
actual seed rows, \(G\), \(M\), \(\operatorname{supp}V\)
and \(\{t\}\) are disjoint, so
\[
                m+h+|M|+v_{\rm phys}+1\le25,
                             \qquad v_{\rm phys}\ge5 .         \tag{1}
\]
If \(8\le n\le14\), interpolation of the actual
\(d\)-moments through degree thirteen gives zero
signed pool at each label and \(m\ge2n\ge16\).
For \(n\ge15\) use only \(m\ge n\); **no** vanishing
of signed pools is imported in that range. Hence
\(m\ge15,\ h\ge2,\ |M|\ge1\), and (1) gives
\(18\le m+h+|M|\le19\).

If this sum is 19, all physical slots are accounted
for: there are exactly five true contrast sites
at five distinct labels. The origin is either seed or
true contrast, because it is neither a member of \(G\)
or \(M\) nor the physical terminal.
If it is seed, pure anchoring on the actual \(Q\)-lift
gives \(Q(1)=0\), so every contrast label avoids both
0 and 1. The last two distinct-clock reverse stops
give the two unmasked-at-last tests \(R=1,Y\) and the
prior \(R=Y-a\) test. The contrast hull times powers
zero through five gives the six paid moments. These
are precisely the [root-one reverse-only obstruction](../erk16-width25-five-contrast-root-one-reverse-only/README.md).
If instead the origin is true contrast, its label 1
and four different labels outside \(\{0,1\}\) occur.
The last two physical contrasts are among the latter,
so the same three reverse tests and six moments give the
[characteristic-103](../erk16-width25-five-contrast-reverse-only-103/README.md)
and [characteristic-zero](../erk16-width25-five-contrast-reverse-only-charzero/README.md)
reverse-only exclusions. No forward condition or
signed-pool conclusion is used in either arithmetic exit.

Thus the sum is 18, forcing \(m=15,\ h=2,\ |M|=1\).
The signed-pool argument has already ruled out
\(8\le n\le14\) at \(m=15\); the only remaining count
is \(n=15\), all distinct physical seeds. There can
be either five or six physical contrast sites there.
The separate \(n=7\) graph theorem uses a genuine
seven-fibre argument and is not replaced by this cap.
