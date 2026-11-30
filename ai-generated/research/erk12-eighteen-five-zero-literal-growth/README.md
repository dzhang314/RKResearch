# Growing raw rank at five ERK12 zeros: literal-terminal exit

**Result.** A strict real width-eighteen ordinary order-twelve
ERK tableau with exactly five zero weights, \(f_5=5,f_6=6\)
and \(k=\dim(F_5\cap\ker B)<\dim(F_6\cap\ker B)\) cannot have
an actual grade-six literal unit-clock terminal. In particular
it cannot be first-adjoint aligned at either backward rank.
In the nonaligned residue \(k=3\), \(BF_5=L_2\) is an actual
clock-invariant rank-two room, and \(c_{18}\ne1\).
No claim is made here about stable raw rank.

Grades are rooted sizes minus one. Put \(C=\operatorname{diag}(c)\),
\(Y=I-C\), \(B=\operatorname{diag}(b)\), \(G=\ker B\),
\(W=\operatorname{Ann}(E_6)\), and \(H_j=F_j\cap G\).
Then \(\dim W=5\) with \(W\) noninvariant, and the one-escape
forward form is
\[
         F_6=F_5+CF_5,\quad
         F_5=U+wP_{r-1},\quad F_6=U+wP_r,\quad
                   \dim U=5-r,\quad 2\le r\le5 .
\]
The known invariant-intermediate gain excludes both
\(F_5\) and \(F_6\) invariant at increase one.
The true terminal weight is nonzero. From \(BF_5\subset W\)
the raw restriction of \(W\) has rank at most \(k\), so
\(\dim(E_6\cap G)\ge5-k\). The true zero-origin slice of this
raw intersection is \(H_6\) by anchored scalar separation.
Therefore
\[
             5-k\le\dim(E_6\cap G)\le \dim H_6+1\le k+2 .
\]
In particular \(k\ge2\). The actual growth is one.
The upper bound on \(k\) follows directly from the
head-label count.

Indeed growth means the true living image of \(F_6\)
is exactly that of \(F_5\), invariant by the actual
clock mark. Let \(u=\dim(U\cap G)\), and let \(m\) be
the number of effective living head labels modulo
the invariant living projection of \(U\). The
two head ranks on those labels, \(\min(r,m)\) and
\(\min(r+1,m)\), agree, so \(m\le r\) and
\(m=r-k+u\). An effective full head label not
effective on living coordinates uses a separate
raw clock in \(G/(U\cap G)\): correct its local
living read by the actual invariant core, then
read the remaining raw feature. Thus the number
\(N\) of distinct fully effective head labels obeys
\[
                           r+2\le N\le m+5-u=r+5-k .
\]
The lower bound follows from noninvariance of
\(F_6/U\); at most \(r+1\) marks would already span
its entire clock-invariant head space. Hence \(k\le3\)
and \(N\le r+3\). This is the exact extension of the
[earlier three-zero head census](../erk12-eighteen-three-zero-growth-complete/README.md#1-exact-head-label-count-including-raw-only-marks)
with one more potential mark.

## 1. Literal grade-six terminal gives the fixed forward problem

If \(e_{18}\in E_6,\ c_{18}=1\), its paid product kills
the terminal read of \(F_5\) and its clock spread \(F_6\).
Its true fixed model is consequently \(F_T=XD\), where
\[
 D=132X^5-330X^4+300X^3-120X^2+20X-1 ,
 \qquad XD(c)=e_{18}+u_0+wQ(c),\quad u_0\in U,\quad Q\in P_r .
\]
The anchored actual nonterminal \(E_6\) quotient by
\(U\) has dimension \(12-1-(5-r)=6+r\), giving at
least this many effective physical reveals. The true
grade-five and grade-six forward tests, local core
clearance and first-common-root transversality are
exactly those of the
[earlier literal growth comparison](../erk12-eighteen-three-zero-growth-complete/README.md#2-nonzero-numerator-the-same-central-cuts-at-larger-length).
The scalar operator \(\mathcal J\) on the five model
roots is fixed anchored interpolation through degree
five and then primitive from zero and evaluation.

## 2. Nonzero numerator, including five unbegun common nodes

For \(Q\ne0\), the earlier central proof at head lengths
two through five works at the same cuts \(r+2,r+3\)
and following event. Its only use of \(N=r+2\) was
when all five common axes are still free at the second
cut, so the previous normal-label counting argument
would fail at \(r=5,N=8\). Here is a replacement that
does not use the number of head labels.

In that case \(r=5,\ U=0,\ Q\) is proportional to
\(D\). At least eight distinct normal labels have
already been revealed. Before the first common
opening the input numerator has degree at most four
and the output numerator has degree at most five
(the same coprime-resolved formulas as in the
published proof). Thus both are identically zero
by the eight ordinary prefix conditions.
The model input is still the entire five-dimensional
coordinate space, from the five untouched common
scalar axes. A common opening must occur: otherwise
all five independent anchored scalar profiles with
zero numerator could be cleared on the entire
nonterminal tableau and would live just on the
literal terminal line. Their scalar models through
grade five are independent, and numerical-model
separation holds through that grade, so this is
impossible. In particular one can use the first actual
common opening, even if it lies after additional
normal reveals. Its true nonzero tie with the zero
output numerator forces its scalar output at that
model node to vanish. This would send all five model
coordinates under the invertible \(\mathcal J\) into a
four-dimensional coordinate room, impossible.
All other central cases are unchanged (the free
coordinate space when there are three or four
untouched common nodes is proper and the fixed
integral has no zero entry). This closes nonzero
\(Q\) at the measured ranks.

## 3. Zero numerator and a missing-node degree-two rigidity

The ordinary rule for \(Q=0\) scores all seven fixed
Lobatto labels: all nonterminal foreign constant
fibres lie in \(U\) and thus have zero pooled mass,
and the positive \((1-X)\) squared hull forces all
seven remaining scores. All five model nodes have
mixed nonzero openings by the true cardinal
diagonal and independent scalar constant
detector tests; no completion can precede all five.
These are the
[actual zero-numerator opening rules](../erk12-eighteen-three-zero-growth-complete/README.md#3-zero-numerator-two-forbidden-successive-completions).
Every model opening uses one effective head label.
There are consequently at most \(N-5\le r-2\)
head-only marks, including a possible zero mark.
The \(6+r\) reveals therefore require at least three
completions, in particular an event after the first
completion.

Before the first completion, say at a model node
\(\gamma\), there are five tied model values and
some \(j\le r-2\) head-only marks. The model
input room is \(zP_s\), \(s=r-1-j\) between one
and four, with nonzero \(z\) at all five nodes.
Completing \(\gamma\) requires
\(\mathcal J(zP_s)\subset (C-\gamma)zP_s\).
For \(s=1,2\) the published full-support \(P_1,P_2\)
rigidity at a model node makes this impossible.
For \(s=4\) the input already has rank five and
the output vanishes at \(\gamma\).
For \(s=3\) the input for the **very next** event
is \(z'(X)P_2\), where
\(z'=(X-\gamma)z\) has four nonzero model values.
That event, whatever its type, would require
\(\mathcal J(z'P_2)\subset(C-a)z'P_2\) at its clock
\(a\). Both rooms have rank three, including if
\(a\) is a second model node. Thus \(K_a=\mathcal J^{-1}(C-a)\)
would preserve the missing-node \(z'P_2\) space.
The following exact rigidity rules this out.

Write \(H=\mathcal J^{-1}\), relabel \(z'\) as \(z\),
and let \(C\) in this paragraph act on the five fixed
model nodes by their numerical values. For node values
\(v\), define the degree-four interpolant \(U_v\) of
\(v/X^2\), the functional \(\ell_*(v)=[X^4]U_v/132\),
and the nowhere-zero model vector \(U_*=X^2D'\).
The
[fixed commutator](../erk12-eighteen-rank-two-coprime-exit/README.md#2-a-five-node-invariant-subspace-rigidity-lemma)
is
\[
       [K_a,C]=(C-a)-U_*\,\ell_*((C-a)\,\cdot).
\]
At the missing node it follows for inputs \(z,Cz\)
that \(\ell_*((C-a)z)=\ell_*((C-a)Cz)=0\):
the two commutator terms vanish there by invariance,
and \(U_*\) is nonzero there. Thus
\[
 \begin{aligned}
 K_a(Cz)&=C K_a z+(C-a)z,\\
 K_a(C^2z)&=C^2 K_a z+2(C-a)Cz .
 \end{aligned}
\]
Write \(K_a z=zR_2\), \(R_2\in P_2\).
On the four nonzero support nodes the first identity
forces \(\deg R_2\le1\) by comparing degree at most
three against the required quadratic. The second
forces \(R_2\) constant by the same four-node
degree comparison. Let \(K_a z=\lambda z\);
\(\lambda\ne0\) because \(H\) is invertible and
\((C-a)z\ne0\).

For completeness, the zero-read eigen equation
really is an identity on all five nodes, including
the missing one. Put \(U=U_z\) and
\(g=U_{(C-a)z}=(X-a)U-tD\), where \(t\) removes
the possible degree-five term. The zero read
means \(\deg g\le3\). By the inverse-integral
formula, \(2g+Xg'=\lambda X U\) on the nodes.
As \(XU=g+aU+tD\), this gives the polynomial
identity
\[
                  (2-\lambda)g+Xg'=\lambda a U
\]
by its degree-four cap and five distinct zeros.
If \(\deg U=4\), this forces \(a=0\) by the top
coefficient. If \(\deg U\le3\), then \(t=0\),
and a nonzero \(a\) would give a nonzero coefficient
of the lowest power of \(U\) in \(2g+Xg'\), which
cannot match \(\lambda XU\) (the same equality
is polynomial since its degree is at most four).
Thus \(a=0\) and the identity makes \(g\) a
nonzero monomial. On the model nodes \(z=Xg\)
would then be nonzero at all five, contradiction.
This proves the missing-node rigidity and the
literal growing-rank exit also for \(Q=0\).

## 4. Alignment and remaining growth scope

Growth makes \(V=BF_5\subset W\) clock invariant
of rank \(5-k\ge2\). At aligned full backward rank
all true \(W=L_5\) rows are terminal-zero, so
\(e_{18}\) is the literal unit-clock terminal
already excluded.

At aligned minimum rank \(W=hP_3+\mathbb R\rho\)
with \(h\) active on at least five labels and
\(\rho\) not in \(hP_3\). No two independent
clock-localized rows can belong to \(W\). If they
share one clock, a nonzero combination would lie
in \(hP_3\) localized at one, impossible. If
their clocks differ, a nonzero combination in
\(hP_3\) occupies just those two clocks, forcing
exactly five active \(h\)-labels and both localized
rows proportional to the \(h\)-restriction at
those clocks. Then \(W\) is the full five-dimensional
invariant spectral span of \(h\), contradiction.
A nonzero invariant space of rank at least two
has two localized independent components. Thus
this aligned minimum rank cannot contain \(V\).

At nonalignment the actual \(E_7,E_8,E_9\) are
the true clock-generated comparison rooms and
\(\operatorname{Ann}(E_9)=L_2\) has rank two.
Every localized row of \(W\) remains in \(W\)
under all clock marks and so belongs to \(L_2\).
Since \(V\) is invariant, \(V\subset L_2\);
it follows \(k=3\) and \(V=L_2\) invariant.
If \(c_{18}=1\), the actual backward generators
make \(W=L_5\) terminal-zero, yielding the literal
marker and the preceding contradiction. Thus the
only growing case not excluded is genuine
nonalignment \(c_{18}\ne1\) with the specified
invariant living rank-two space. No ordinary
reverse tableau was presumed.

The companion stock module checks the count and
degree budgets. The forward root and invariant
space arguments are written exact tableau proofs.
