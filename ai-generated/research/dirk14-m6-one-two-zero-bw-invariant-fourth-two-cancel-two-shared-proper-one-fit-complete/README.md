# Real DIRK14 M6 (1,2): same-clock sixth-grade transfer closes the one-fitted-head case

**Exact scope.** Original real ordinary order-14 lower triangular RK
on 19 stages, full \(E_{11}\), actual M6 double gain \(E_7\to E_8\),
actual \((k,z)=(1,2)\), zero numerical \(bw\) pools, and true
\(F_4=U_f\). Assume \(h=e=2\), both shared roots proper, and the
actual reverse-core clock \(\theta\) distinct from both. If exactly
one shared head is fitted (its own true ordinary clean singleton has
signed \(d=0\)), the original tableau is impossible. This is separate
from the already excluded simultaneous fit, and does not rule out
two mismatched heads, a genuinely shared \(\theta\), or canceled
origin. No unrestricted stage-bound change is claimed.

## 1. The sole paid third cut and two actual same-clock raws

Use the [one-fit fixed-cut proof](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-proper-one-fit/README.md).
It leaves only \(j=\deg\Omega=3\), \(\rho\in\Omega^{-1}(0)\), and
\(L(\rho)=0\), where \(\rho\) is the fitted proper shared clock, \(a\)
the other, and the true \(F_5=U_f+\mathbb R wL(c)\) with \(L\ne0\).
The literal fitted head raw \(h\) at \(\rho\) is strictly before its
actual ordinary clean pivot \(i\), and \(w_h=W_\rho\ne0\).
Both coordinates have every actual \(U_f\) vector zero, and
\(w_i=0\). These are physical statements in the original full raw
trace away from \(\theta\), not consequences of merging a repeat.
It follows that **all true \(F_5\) vectors vanish at \(h\)** and all
true \(F_6=U_f+wP_2\) vectors vanish at \(i\).

Keep the parent's actual earlier matching: on each of the three
fitted head labels \(t\) of \(\Omega\) the strict earlier
restriction is matched modulo the true localized \(U_f\) by
\(p(t)+W(t)Q(t)=0\) for an input \(p(c)+wQ(c)\); \(W=-f/u\) is
well-defined and nonzero on those fitted labels. At \(a\) the
separate actual earlier head has ratio \(W_a\), which need not
equal \(-f(a)/u(a)\). The anchor \(p(0)=0\) and these four head
conditions suffice to cancel the entire strict prefix before \(i\)
with genuine \(U_f\) corrections: this includes the original
adaptive detector at a headed \(\theta\), and every earlier clean
core mask. No hypothetical match at a later sample is used here.
All five interpolation clocks \(0,a\) and the three roots of
\(\Omega\) are distinct.

## 2. Two matched grade-five inputs pay exactness at the earlier head

First put \(p=x(x-a)\Omega\), monic of degree five. With \(Q=0\)
all four head matches hold and \(p(0)=p(\rho)=0\). Choose the
true core correction \(g\in U_f\) so \(p(c)+g\) vanishes on the
strict prefix before \(i\). Its pivot value is also zero because
\(i\) is clean and \(p(\rho)=0\). Triangularity makes its advance
zero at both \(h\) and \(i\). The scalar model of that advance
is \(Ip\), and its pure error is in the actual \(F_6\). The
clean raw \(i\) therefore gives \(Ip(\rho)=0\).

At \(h\), \(Ag\) is in \(F_5\) and is zero there. Hence
\((A p(c))_h=0=Ip(\rho)\). Every scalar polynomial of degree
at most four was already integrated exactly at \(h\), because
its advance error is in \(F_5\), which vanishes there.
As \(p\) is monic of degree five, it spans the new scalar
direction; thus **all of \(P_5\) is integrated exactly at \(h\)**.
The zero primitive is used to transfer this measured equality
to the earlier same-clock head, not asserted to contradict
a separate Fubini identity.

Next let \(p_0\) be the unique scalar polynomial of degree at
most four with
\[
  p_0(0)=0,\qquad p_0(a)=-W_aL(a),\qquad
  p_0(t)=-W(t)L(t)\quad (\Omega(t)=0).
\]
These are exactly the four earlier matching conditions for
\(Q=L\). At \(\rho\) they give \(p_0(\rho)=0\) because
\(L(\rho)=0\). The genuine grade-five input
\(p_0(c)+wL(c)+g_0,\ g_0\in U_f\), can therefore be made zero
through \(i\), including \(i\). Its advance is zero at \(h,i\).
At clean \(i\) this gives \(Ip_0(\rho)=0\) by the true \(F_6\)
grade. At \(h\) the scalar \(p_0\) is already integrated
exactly, and \(Ag_0\) is zero because it is pure \(F_5\).
Thus the actual \((A(wL(c)))_h=0\). Along with \(AU_f\subset
F_5\), this proves \(A F_5\) vanishes at \(h\).

## 3. The full sixth flag, not merely the monomial defect

Use the actual elementary stage vectors of rooted trees with
stage grade equal to tree size minus one. A unary root advances
its child stage vector by \(A\); a root with several branches
multiplies their single-branch advances coordinatewise. The
scalar models follow identical integration and multiplication.

For every unary root of grade at most six its child is in
\(E_5=P_5(c)+F_5\). Its entire pure error vanishes at \(h\):
the scalar component is integrated exactly through degree
five by §2, and its pure component has \(A\)-advance zero at
\(h\). For a nonunary root of grade at most six, the branch
advance factors have positive individual grades whose sum
is at most six. Thus each such grade is at most five and
each factor already equals its true scalar model at \(h\).
Their product equals the scalar product model at that same
raw. The leaf has no error. Taking linear spans of the actual
rooted errors now shows the **whole \(F_6\)** vanishes at \(h\).
This contradicts \(w\in F_6\) with \(w_h=W_\rho\ne0\).
No numerical \(E_8\) equality, extra stage removal, or
unpaid head-square moment is needed.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Both modes verify the exact parent manifest and rerun its
independent arithmetic. The same-clock rooted argument above
uses no new finite arithmetic or compiler.
