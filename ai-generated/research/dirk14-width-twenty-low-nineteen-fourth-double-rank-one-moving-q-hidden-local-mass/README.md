# The hidden moving-\(q\) one-line DIRK14 core needs a nonzero local mass

**Scope.** Retain the exact real ordinary lower triangular
order-fourteen width-twenty invisible chart of the
[hidden local-rank lemma](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-hidden-local-rank/README.md):
\((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\), \(f_5=3\),
maximal clock-invariant \(U=\mathbb R u\subset M_4\) at
the single forward clock \(\tau\ne1\), true \(M_2=\mathbb Rq\)
with \(q\notin U\), and \(g|_H=0\) on
\(H=\{i:c_i\ne\tau,\ q_i\ne0\}\).
A clean is an actual row off \(\tau\) with \(q_i=0\)
and nonzero ordinary weight. Fix the actual quartic
pure vector \(v\in F_4\setminus Z\) of that proof. We
exclude zero local mass below; the nonzero-mass
subcase is only narrowed by actual support tests.

## 1. The exact local discrepancy and its two kinds of pairing

The hidden local-rank proof gives a nonzero polynomial
\(P\in\mathcal P_4\) with \(v_i=P(c_i)\) on \(H\), and
\(b\odot v=\alpha u+q T(C)\) with \(T\in\mathcal P_2\).
These use respectively \(q\odot v\in M_6\) by
\(4+7=11\) and \(b\odot v\in M_4\) by \(4+9=13\).
Define the actual vector \(m_\tau\) to be
\(P(c)-v\) on the entire \(\tau\) fibre, extended by zero
elsewhere, and write
\[
 K=b^{\mathsf T}m_\tau
     =P(\tau)\sum_{c_i=\tau}b_i-T(\tau)\sum_{c_i=\tau}q_i .
 \tag{1}
\]
The \(u\) term drops because \(u\) is local and kills
the unit. As \(P(c)-v\in E_4\) is zero on \(H\),
both \(u\) and the actual \(q\)-restriction to \(\tau\)
annihilate \(m_\tau\). This is a covector pairing,
not a pointwise vanishing of \(q\odot m_\tau\).
The true \(M_6=U\oplus q\mathcal P_4(C)\) therefore
annihilates \(m_\tau\), so \(m_\tau\in E_7\).

The ordinary scalar pairing valid in both mass cases is
\[
 \int_0^1 P(X)p(X)\,dX
     =\sum_{\rm clean\ i} b_i P(c_i)p(c_i) +K p(\tau),
                                   \quad p\in\mathcal P_9 .
 \tag{2}
\]
Indeed \(b\odot v\in M_4\) kills all these actual scalar
inputs, and the remainder vanishes on \(H\), equals
\(b_iP(c_i)\) on the cleans, and has the single
numerical pool \(K\) on the core fibre. All other
off-core entries vanish by their zero ordinary
weights. This is not a claim that \(m_\tau\) vanishes
on the individual core rows if \(K=0\).
With \(L_j\) the shifted Legendre polynomials and
\(K_6\) their ordinary reproducing kernel, the original
\(E_7\) scalar model of \(m_\tau\) is
\[
                          K K_6(X,\tau)+\gamma L_7(X).
 \tag{3}
\]
This follows from the exact degree \(7+6=13\) pairing
against \(\mathcal P_6\). It is zero at each clean
clock by actual \(m_\tau\) support and \(F_7\) vanishing
there.

## 2. Exclusion of \(K=0\)

Equation (2) gives at least three cleans: for a hull
\(B\) of at most two distinct clean clocks, testing
with \(p=P B^2\), of degree at most eight, would give
\(\int_0^1 P^2 B^2=0\).

First assume the literal-first coordinate of \(m_\tau\)
is zero, i.e. \(\tau\ne0\) or \(P(0)=0\).
The true literal first clock is zero and all pure
fields vanish there. With \(K=0\), (3) thus forces
\(\gamma=0\), so \(m_\tau\in F_7\). To drop a grade
use the precise
[original forward clock-exit kernel](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-visible-exterior-cut/README.md#2-shared-forward-flags-and-the-genuine-exterior-axes):
\(\{f\in F_7:Cf\in F_7\}=F_6\), since \(F_6\)
is a codimension-one subspace with this property
and \(F_7\) is noninvariant. The actual \(m_\tau\)
is clock-local, so \(Cm_\tau=\tau m_\tau\) and
\(m_\tau\in F_6\). Now \(b\odot m_\tau\in M_6\)
by \(6+7=13\). It is supported at \(\tau\), so its
representation in \(U+q\mathcal P_4(C)\) has zero
cyclic polynomial by the at least six distinct
actual \(H\) clocks. Hence \(b\odot m_\tau\in U\).

Put \(\tilde v=v+m_\tau\). The ordinary mark
\(b\odot\tilde v\in M_4\); the actual \(\tilde v\)
matches \(P\) on both \(H\) and the whole core.
For any \(Q\in\mathcal P_2\) the original mask
\[
                (P Q)(c)-Q(C)v-Q(\tau)m_\tau \in E_6
 \tag{4}
\]
has scalar model \(PQ\). The two pure corrections
are in \(F_6\), by \(4+2=6\) for \(Q(C)v\) and the
actual local grade drop for \(m_\tau\); a higher
grade multiplication of \(m_\tau\) is not being
used. The mask is zero on every original \(H\) or
\(\tau\) row. On a clean it equals \(P(c_i)Q(c_i)\).
Clear its exterior unweighted coordinates other
than the literal first by the genuine \(F_6\) axes.
At a literal exterior ghost one must instead select
\(P(0)Q(0)=0\); this step is explicit below.

If there are exactly three cleans, (2) with
\(p\in B\mathcal P_6\) gives \(BP=\kappa L_7\) for
\(\kappa\ne0\). All three are proper Gauss roots,
and \(P(0)\ne0\). Thus the literal first is an
unweighted exterior ghost, not an \(H\) or core
row (on those rows \(P\) matches \(\tilde v\)),
and not a weighted clean at zero. At the first
actual clean \(r\) take \(Q=X(X-r)\) in (4).
This kills the ghost and \(r\); only the two
physically later clean raws \(a,t\) can remain.
The true primitive error is in \(F_7\) and vanishes
at \(r\), so the actual zero read yields
\[
                   \int_0^r \frac{X L_7(X)}
                                       {(X-a)(X-t)}\,dX=0 .
\]
This is exactly the fixed 105-role scalar exclusion of
[the older polynomial gates, §2](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#2-fixed-gauss-and-three-later-gates),
with three distinct actual Gauss roots, not a
transfer of its different rank tuple.

Whenever there are at least four proper cleans,
the [general actual-mask construction, §§2–4](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-visible-complete/README.md)
applies. Its requirements there are the original
\(E_6,E_7\) scalar splits, the clean \(E_7\) axes and
\(F_7\) vanishing, \(B_*\) of rank seven with zero
clean restriction, and the literal first-zero flag.
All are independently paid in the hidden chart.
Four proper cleans already supply the first proper
clean and three later proper axes; the invoked
construction does not use cubic visibility. It
excludes the resulting two scalar primitive
equations for either spectral branch.

It remains four non-Gauss cleans in physical order
\(0,r,a,t\), with the literal first clean at zero.
The clean reciprocity of the general mask proof
uses only the true original axes and gives
\(L_6(z)=(\lambda z-1)L_7(z)\) at the proper clean
labels. Put \(M=L_6+(1-\lambda X)L_7=X(H_*-\lambda L_7)\),
\(H_*=(L_6+L_7)/X\). By (2), \(BP\) has degree
at most eight and is orthogonal to \(\mathcal P_5\),
hence lies in \(\operatorname{span}(L_6,L_7,XL_7)\).
Two distinct proper clean zeros force
\(BP=\kappa M,\ \kappa\ne0\). The actual mask (4)
with \(Q=X(X-r)\) has support only on the two
later cleans \(a,t\), and yields their
scalar primitive \(J[M/((X-a)(X-t))](r)=0\).
For \(\lambda=0\) this is the fixed 60-role
scalar exclusion of the older §2 at three
actual distinct proper \(H_*\) roots.

For \(\lambda\ne0\) use the actual reverse input
\[
        b\odot((X-t)P)(c)-(C-tI)(b\odot\tilde v).
 \tag{5}
\]
It is supported only on the actual earlier cleans
\(0,r,a\): the contrast preceding multiplication
by \(C-tI\) is already zero on every \(H\) and core
row. The scalar degree in (5) is at most five.
Its genuine reflected primitive error is in
\(M_6=\operatorname{Ann}E_7\) by \(5+8=6+7=13\);
the signed mark lies in \(M_5\) since it is the
clock advance of \(b\odot\tilde v\in M_4\), and its
transpose advance is also in \(M_6\).
The transpose read at the actual latest clean row \(t\)
is zero, and its genuine \(E_7\) axis annihilates
the error. As \(b_t\ne0\), this gives
\(\int_t^1 (X-t)P(X)\,dX=0\).
With \(Q_r=[L_7(r)H_*-H_*(r)L_7]/(X-r)\), the two
reads are precisely equations (3) and (4) of the
[older scalar paired gate, §3](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#3-the-last-origin-clean-case),
up to nonzero common factors, since
\(M=X(X-r)Q_r/L_7(r)\) and \(BP=\kappa M\).
All proper labels are distinct, \(L_7(r)\ne0\),
and \(H_*(r)=\lambda L_7(r)\ne0\); the older
scalar contradiction therefore applies. Neither
its saturation nor any older tableau hypothesis
is imported.

Finally if \(K=0,\ \tau=0,\ P(0)\ne0\), do **not**
drop \(m_\tau\) to \(F_6\). Its model is
\(-P(0)L_7\) by the value at the literal first,
so all actual clean clocks are Gauss by (3).
They are all proper because the zero clock is
the core. Equation (2) still gives at least three
cleans. At four or more the actual-axis construction
applies. At exactly three, \(BP=\kappa L_7\) as
before. With \(Q=X(X-r)\), use
\((P Q)(c)-Q(C)v\) of true grade six, without any
\(m_\tau\) subtraction. The factor \(X\) now kills
the entire \(\tau=0\) fibre physically. Any
unweighted exterior rows are genuine removable
pure axes (the literal first is core), and the
clean \(r\) is killed by \(X-r\). The same actual
two-later-read and 105-role scalar contradiction
apply. This completes the exclusion of every
\(K=0\) case.

## 3. Nonzero mass: an exact virtual-sample mask, not a detector

Assume \(K\ne0\). If all cleans are Gauss, (3)
at any clean \(z\) gives
\(K K_6(z,\tau)=0\), forcing \(L_7(\tau)=0\)
by Christoffel--Darboux and \(z\ne\tau\).
In particular \(\tau\) is proper in this case.
If instead all cleans are non-Gauss, their common
pencil follows from the original axes. At each
actual clean \(z\), divide (3) by \(L_7(z)\ne0\)
and use
\[
 \frac{K_6(z,\tau)}{L_7(z)}
    =\frac72\left[-\lambda L_7(\tau)
          +\frac{M(\tau)}{z-\tau}\right].
\]
There are at least two distinct actual cleans,
and the displayed values are equal at both.
Hence \(M(\tau)=0\), \(L_7(\tau)\ne0\).
For proper \(\tau\) this puts \(\tau\) in the
same \(W_\lambda=H_*-\lambda L_7\) root bank.

For precise mask availability let \(G\) be the
actual clean coordinate space and take an actual
clock-local \(h_\tau\in E_7\) on the \(\tau\) fibre
with ordinary mass \(k=b^{\mathsf T}h_\tau\ne0\)
(for example \(m_\tau\)). On
\(G^\sharp=G\oplus\mathbb R h_\tau\), the restriction
of \(M_7\) has rank one. Indeed \(B_*=M_6+CM_6\)
annihilates \(h_\tau\) by its actual \(E_7\)
membership and \(C h_\tau=\tau h_\tau\), and
annihilates all clean axes. The restriction is
nonzero already on a clean axis, which is not in
\(E_6\). Thus \(G^\sharp\cap E_6\) is exactly the
one-dimensional-codimension hyperplane obtained
from scalar pairing. For a combination
\(\sum a_i e_i+a_\tau h_\tau\) its non-Gauss
amplitude row is
\(\sum a_i b_i L_7(c_i)+a_\tau k L_7(\tau)=0\).
In the Gauss case the literal-first value of
\(h_\tau\) is zero since \(\tau\) is proper, so
the exact \(L_7\) model-coefficient row is
\(\sum a_i b_i L_6(c_i)/c_i+
 a_\tau k L_6(\tau)/\tau=0\).
These follow by the same grades and normalizations
as for the actual clean axes. All effective
coefficients are nonzero.

Consequently, for any three distinct proper
samples chosen from the actual cleans and this
one virtual \(\tau\) node, the true grade-six
masks formed from their actual vectors have scalar
models \((XW/S)\mathcal P_1\), where \(S\) is their
monic hull and \(W=L_7\) or \(W_\lambda\) in the
corresponding branch. This is the same
Christoffel--Darboux calculation, with \(k\)
used only as the mass of the physical local
vector. It says nothing about the timing of
that vector's support and **does not make
\(\tau\) a physical detecting row**.

For instance, if \(\tau\ne0\) and there are at
least three proper actual cleans, let \(r\) be
the earliest such physical row and let \(J\) be
the actual \(\tau\) raws strictly after \(r\).
Necessarily
\[
                       b|_J\in\operatorname{span}(u|_J,q|_J).
 \tag{6}
\]
Otherwise linear duality gives an \(h_\tau\)
supported in \(J\), orthogonal to \(u,q\), with
nonzero ordinary mass. It is in \(E_7\) by the
true \(M_6\). Its support and that of two other
proper actual cleans are then all later than
\(r\). The two genuine scalar primitive reads
of the augmented masks at the **actual clean**
\(r\) contradict the fixed Gauss or moving-pencil
scalar impossibility used by the general mask
proof. No earlier physical coordinate is deleted.

If \(\tau=0\), keep the literal first separate.
There cannot be a clean at this clock. The
Gauss case is impossible by \(L_7(\tau)=0\),
and exactly two cleans are impossible: testing
(2) with \((X-\tau)B\mathcal P_6\) in that
count would make \((X-\tau)BP\) a nonzero multiple
of \(L_7\) and make \(\tau\) Gauss. Four proper
cleans are impossible by the ordinary actual-axis
argument. Thus precisely three proper non-Gauss
cleans remain in this subcase. On \(G^\sharp\)
take \(h_\tau=m_\tau\). Since the literal first
is not clean, the actual clean axis model
coefficients satisfy
\(\gamma_i=b_i K_6(0,c_i)=(7/2)\lambda b_i L_7(c_i)\).
The \(L_7\) scalar model-coefficient form on
\(G^\sharp\) vanishes on \(E_6\cap G^\sharp\);
by the exact hyperplane and the clean coefficients
it is \((7/2)\lambda\) times the non-Gauss
amplitude form there. Hence the coefficient in
(3) is \(\gamma=(7/2)\lambda K L_7(0)\).
At the actual literal first, use
\((m_\tau)_1=P(0)\), \(K_6(0,0)=49\) and
\(L_7(0)=-1\) to obtain
\[
                         P(0)=\tfrac72(14+\lambda)K .
\tag{7}
\]
No zero-clock row has been substituted as a
proper sample or a detector in this argument.

Equations (6)–(7) are necessary restrictions of the
remaining nonzero-mass branch, not its exclusion.
The exact \(K=0\) exclusion above does not settle the
invisible chart, the rank tuple as a whole, or the
unrestricted stage count. No arithmetic was rerun.
