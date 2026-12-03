# Real DIRK14 M6 (1,2): clean selectors and two literal cuts for an unsaturated fourth head

**Scope.** Original real ordinary width 19, order 14, lower triangular
\(A\), full \(E_{11}\), actual double gain \(E_7\to E_8\), actual
\((k,z)=(1,2)\), live numerical \(q,bw\), nonlocal actual cubic \(d\),
and \(f_5=3\) with \(F_4\not\subset U_f\). Only the eleven- and
twelve-head patterns in the
[genuine fourth-square proof](../dirk14-m6-one-two-live-bw-nonlocal-unsaturated-escaping-square-support/README.md)
remain. We give actual clean selectors, exclude an unheaded reverse-core
clock, and obtain the exact two-cut cofactor, including a possible
exterior head at a zero of the ordinary multiplier. The whole chart
is not excluded; in particular we do not infer \(U_f\subset F_5\).

Write \(X=w+u_X\in F_4\) for the genuine fourth head and
\(U_r=\mathbb R\ell\) supported at clock \(\theta\).
Keep the normalized **actual** \(d=q+\ell_0,\ \ell_0\in U_r\).
We have \(bX=dR,\ bU_f\subset U_r,\ M_5=dP_2,
M_6=U_r+dP_3,\ M_7^0=U_r+dP_4\).
Use \(V=\operatorname{Ann}U_r,\ K\) the simple head hull,
\(H=1\) or \(x-a\) for optional headless \(d\)-live \(a\),
three canceled roots \(J\), \(f=G/J\), \(S=uJ\) with constant
\(u\ne0\), \(W=-f/u\), and the nonzero constant \(M_d\)
in \(\mu_d=M_d/(HK)'\).
At each head \(\mu_{dX}=W\mu_d\), \(\mu_{dX^2}=W^2\mu_d\)
and \(W\mu_d\ne0\). At a formal headed fixed label,
\(\mu_b=\beta_t+R(t)\mu_d(t)/W(t)\); at a formal unheaded
\(J\)-label, \(\mu_b=\beta_t\). The \(\beta_t\) are fixed
positive Lobatto masses, not individual raw signs.

## 1. Actual clean selectors at a formal class trace

Take a formal \(J\)-clock \(t\) whose trace \(V|_t\) is the full
space constant on the classes of an actual partition.
Off \(\theta\) it is the full raw space, hence its classes are
singletons. The local generators are \(1_t,X|_t,U_f|_t\).
On every class of nonzero ordinary mass \(U_f\) is zero:
localize \(bU_f\subset U_r\) and pair with the class indicator.

If unheaded, \(X|_t\in U_f|_t\), and \(d\) kills the local
trace since it kills the localized \(U_f\) and \(\mu_d(t)=0\)
at an unheaded \(J\)-label (distinct from \(a\)).
There is one net-live ordinary class, of mass \(\beta_t\):
all such classes have identical complete trace \(1,0,0\).

If headed with \(R(t)\ne0\), the local vectors
\(1_t-X/W(t), X\) are orthogonal for the ordinary form,
with norms \(\beta_t>0\) and \(R(t)W(t)\mu_d(t)\ne0\).
Since the local \(U_f\) is in the radical, this form has
rank two. Thus there are exactly two net-live ordinary
classes. Their \(X\)-values must be distinct, since otherwise
their complete trace would coincide. The literal \(bX=dR\)
makes \(d\) zero on every other class as a pooled test.
The exact signed determinant
\(\mu_d\mu_{dX^2}-\mu_{dX}^2=0\) is the product of both class
\(d\) masses and their squared amplitude difference.
Exactly one class has nonzero \(d\), with amplitude \(W\).
The other ordinary-live class has \(X=0,\ U_f=0\), zero
\(d\) mass, and ordinary mass \(\beta_t\).

If headed with \(R(t)=0\), every net-live ordinary class
has \(X=0,\ U_f=0\). There is exactly one such class, of
mass \(\beta_t\), by equality of complete profiles and
the nonzero pool. Let \(B\) index the other classes.
For \(r=\dim U_f|_t\), there are \(r+1\) classes in \(B\);
the local core lies inside their coordinate space.
Both \(d_B\) and \((dX)_B\) annihilate that \(r\)-space:
the second read is paid at the true grade \(4+6=10\).
Since \(\mu_{dX}\ne0\) and the removed clean class has
\(X=0\), \(d_B\ne0\) and \((dX)_B=\xi d_B\).
The measured moments give \(\xi=\mu_{dX^2}/\mu_{dX}=W\)
and \(d_B(1)=\mu_d\), so the clean class is \(d\)-silent.
This allows several \(d\)-live raws on the other classes.
The same two headed arguments also apply at a headed
formal terminal label outside \(J\): they use only
its head formulas and positive \(\beta_t\), not \(J(t)=0\).

In each case the actual clean class selector \(\chi_t\)
lies in \(V\) and has \(d(\chi_t)=0\), hence lies in
the true \(D_0=\operatorname{Ann}(U_r+dP_4)=E_6+\mathbb R e_s\)
by its single-clock support. For a proper \(t\), set
\(P_t=G/[(x-t)G'(t)]\). In the
[true Gram decomposition](../dirk14-m6-one-two-live-q-gram-single-exception/README.md)
its \(P_6(c)+\mathbb R e_s\) component equals
\(P_t(c)-P_t(1)e_s\): both vectors pair ordinarily
to \(\beta_t p(t)\) against every \(p(c)\) of degree
at most six and to zero against \(e_s\), by exact
Lobatto integration through degree twelve. Hence
\(\chi_t+P_t(1)e_s\) is genuine grade six of scalar
model \(P_t\). All \(F_7\) entries at its clean
class vanish since \(U_f\) and \(w=X-u_X\) vanish there.

Two proper \(J\)-labels cannot both have such selectors.
At the earliest member of either clean class, the
other grade-six input (including its terminal correction)
is zero through that physical row. Its advance cannot
have zero scalar primitive there by the exact
[ordered proper-cardinal gate](../dirk14-m6-two-two-live-bw-gram-formal-clean-profile/README.md)
Section 5. For eleven heads this forces \(a\) proper:
if \(a=0\) there are three proper \(J\)-labels, at least
two with class traces. Thus in both cases the \(J\)-roots
are \(0,\sigma,\theta\) with \(\sigma,\theta\) distinct proper
fixed labels, and \(\theta\) is genuinely nonclass.
The clean selector at \(\sigma\) is a literal singleton
row \(i\), since \(\sigma\ne\theta\).

## 2. Two unmodified columns and their true models

Let \(P\) be monic on the five fixed proper Lobatto
clocks other than \(\sigma\), proportional to \((x-\theta)f\).
Scale the grade-six \(\sigma\) selector with its terminal
correction by \(\sigma P(\sigma)\) to get \(R_6\) with
scalar \(xP\). The true \(E=A R_6\) is zero before \(i\)
since \(Ae_s=0\); its actual model is
\(T(c)+u_E+w U_3(c)\), with \(T=I[xP],
u_E\in U_f,\ \deg U_3\le3\).
Its nonzero physical value at \(i\) is \(T(\sigma)\),
so \(\delta_i=T(\sigma)/[\sigma P(\sigma)]\ne0\).

In forward indices, apply \(N=A^{\mathsf T}\) to
\(bR_6-b_sP(1)e_s\), a literal input supported only at \(i\).
Its output \(D_*\) is zero after \(i\). The pure part
of \(bR_6\) belongs to the actual \(M_6\): \(bU_f\subset U_r\)
and \(bw=dR-bu_X\) give \(b(wP_2)\subset dP_3+U_r\).
Its advance, and the degree-six scalar integration-by-parts
error, lie in \(M_7^0\). Also \(N e_s-b(1-L_7(c))\in M_7^0\):
on \(E_6\) the first term evaluates the scalar primitive at
one since \(F_7\) is terminal-zero, the \(b\) term integrates
that same scalar, and the \(bL_7\) term is zero by the
\(6+7=13\) test and Legendre orthogonality. All are
zero at the literal terminal. Therefore
\[
\begin{split}
 D_*&=b S_1(c)+\gamma\ell+dV_4(c),\qquad \deg V_4\le4,\\
 S_1(x)&=\int_x^1 tP(t)\,dt-b_sP(1)(1-L_7(x))
      =\frac{\sigma}{1-\sigma}\int_x^1(1-t)P(t)\,dt .
\end{split}
\]
The last equality follows from the derivatives, using
\(P(1)D=(x-\sigma)P/(1-\sigma)\), and common zero at one.
The fixed arithmetic verifies \(T(\sigma)\ne0\) and the
nonzero \(T(t)S_1(t)\) at each of the five other proper
fixed sites (the opposite primitive also follows
by reflection from the ordered proper-cardinal gate).
No numerical \(E_8\) equality is used in these cuts.

## 3. Local product, actual exterior assignment, and the cofactor

At a clock other than \(\sigma\), \(D_*,E\) have disjoint
physical supports, so their local pairing is zero.
The \(\ell\) term is zero on the actual \(E\in V\).
If \(\theta\) were unheaded, its \(E\) trace would be
\(T(\theta)1_\theta+u_E|_\theta\); \(\mu_d(\theta)=0\)
since only \(a\notin J\) can be headless and \(d\)-live.
The actual local pairing would then be
\(0=\beta_\theta T(\theta)S_1(\theta)\), impossible.
Thus \(\theta\) is headed without assuming specific
raw \(b,d\) supports or a product detector there.

Put \(L_+=T+WU_3\). On \(\theta\) the \(d\)-read of \(E\)
is \(\mu_d L_+\), and its ordinary read is
\(\beta_\theta T+\Delta_\theta L_+\), by
\(bU_f\subset U_r\) and \(\mu_{bw}=R\mu_d=\Delta_\theta W\).
The actual zero pairing gives
\[
            L_+(R S_1+W V_4)=-\beta_\theta W T S_1/\mu_d
            \qquad\text{at }\theta.                    \tag{1}
\]
If \(a\) is present, unheaded and distinct from
\(\sigma,\theta\), the same disjoint supports give
\(0=T(a)[\mu_b(a)S_1(a)+\mu_d(a)V_4(a)]\).
This measures the actual \(V_4(a)\) since
\(T(a)\mu_d(a)\ne0\), without selecting a \(d\)-live
raw there or ordering same-clock copies. This is a
localized zero pairing from actual supports, not a
global Fubini relation counted as an independent gate.

For every exterior head \(t\ne\theta\), put it in
\(\Omega\) if **all** its \(d\)-live raws are strictly
before \(i\), and in \(\Xi\) otherwise. Its nonzero
pool ensures at least one \(d\)-live raw; \(i\) is
\(d\)-silent, so the second choice ensures a later
one. In the first choice the entire pooled \(d\) read
gives \(L_+(t)=0\). In the second, on a later \(d\)-live
raw we have \(b/d=R(t)/W(t)\). Indeed when \(R(t)\ne0\),
\(bX=dR\) makes it ordinary-live, hence \(U_f=0\)
there since \(t\ne\theta\). At a nonformal head
\(1_t\in U_f+\mathbb R X\) and the signed pooled
reads then give \(X=W(t)\); at a formal head that
follows from Section 1. If \(R(t)=0\), at a formal
exterior head its unique ordinary-live clean class
is \(d\)-silent. At a nonformal \(R=0\) head the
ordinary form is zero on the entire local trace
since \(bX=0\) and \(U_f\) is radical; the trace
is full raw outside \(\theta\), so \(b=0\) at all
its raws. Thus the later ratio is valid also at the
possible exterior zero of \(R\), even with physical
\(d\)-support straddling \(i\).

Use the monic hulls of these sets, with product
\(K_{\rm ext}=K/(x-\theta)\), and set \(j=\deg\Omega\).
The actual cuts give
\[
 L_+=\Omega A_*,\qquad L_-=(R S_1+W V_4)/H=\Xi B_* ,
 \qquad \deg A_*\le7-j,\quad \deg B_*\le j-3 .
\]
Here the division by \(H\mid R,W\) is prior exact
polynomial division; no actual head has \(H=0\).
Their product degree is at most four and neither
polynomial is zero by (1).

On each of the four \(f\)-roots \(t\), \(L_+(t)=T(t)\).
If \(t\ne a\), its unheaded nonformal trace has
\(\mu_b(t)=0\) (also if no raw exists there).
The true \(\Delta_t=-\beta_t\) gives
\((R/H)(t)/K(t)=\beta_t f'(t)/(uM_d)\).
If \(t=a\), substitute the paid \(V_4(a)\) above,
\(W/H(a)=-f'(a)/u\), and \(\mu_d(a)=M_d/K(a)\);
the result is the same
\(L_-(a)=\beta_a f'(a)K(a) S_1(a)/(uM_d)\).
Thus each of the four product samples equals
\[
     (A_*B_*)(t)=\frac{\beta_t(t-\theta)f'(t)}
                          {uM_d}\,T(t)S_1(t).
\]
At \(\theta\), (1) gives the corresponding fifth sample
with \((t-\theta)f'(t)\) replaced by \(f(\theta)\),
using \(\mu_d(\theta)=M_d/[H(\theta)K_{\rm ext}(\theta)]\).
These are a common nonzero multiple of the five
values of the fixed quartic \(\mathcal F_\sigma\)
in the [fixed quintic cofactor arithmetic](../dirk14-m6-one-one-nonlocal-constant-live-complete/README.md)
(only its polynomial arithmetic is used).
Therefore \(A_*B_*=\mathrm{const}\,\mathcal F_\sigma\),
and \(3\le j\le7\) with both degree bounds attained.
Here \(j\) counts the defined real exterior assignments,
not the number of individual earlier head rows.
In particular a head assigned later at a zero of \(R\)
may have an earlier \(d\)-live copy; it is not silently
erased in a low-prefix argument.

## Replay

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
The two modes pin all physical inputs and checked fixed
arithmetic. The fixed driver rechecks all proper and
cofactor guards (python-flint needed). Independent
exact rational controls test the local signed product
at \(R=0\) and \(R\ne0\), and the headless cancellation.
No Lean or unrestricted stage-count assertion is made.
