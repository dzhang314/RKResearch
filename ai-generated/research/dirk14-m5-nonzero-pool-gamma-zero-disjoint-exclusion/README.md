# Real DIRK14 M5: nonzero pools with γ=0 and a disjoint escaping fourth are impossible

**Scope.** Real original width-19 ordinary order-14 DIRK,
full \(E_{11}\), actual \(M_5\) double gain, \((k,z)=(2,2)\),
saturated \(f_5=4\) and nonzero numerical \(q\)-pools.
Use \(\gamma\) from the
[support and residue reduction](../dirk14-m5-two-two-nonzero-pool-support-and-residues/README.md)
and suppose \(\gamma=0\), \(F_4\ne U_f\),
and the actual head \(w\) is pointwise disjoint from
\(U_f\). Then no such tableau exists. In particular this
excludes \(f_4=3\) in this zero-\(\gamma\) chart because
disjointness follows at that rank. True escaping overlap
at \(f_4=2\), invariant fourth, unsaturated fifth and
the global real 19–21 stage interval are unchanged.
No assumption \(S=0\) or zero numerical \(q\)-pools is used.

## 1. The eight actual clean axes and its triangular pure contrast

The support theorem gives exactly seven distinct true
head labels, the eight positive fixed Lobatto **ordinary
pooled** masses, and \(bw,bU_f\subset U_r\).
The actual 17-dimensional numerical trace \(D_\infty\)
contains \(E_8\), is clock-local, and each block is
spanned by the unit, \(w\), and \(U_f\) directions.
The true lower cap gives a head \(v=w+u\in F_4\),
\(u\in U_f\). Its actual terminal-zero grade-eight square
is \(v^2=wP(c)+u_8\) with \(\deg P\le4,\ u_8\in U_f\):
the single scalar line \(H_8=L_6+L_7\) is tested at the
literal terminal where \(H_8(1)\ne0\).
On actual heads disjointness gives \(v=w=P(c)\ne0\).
In particular \(P\ne0\). The same actual terminal
identity is \(e_s=G(c)+u_s+wS(c)\), \(G=xD,\ D=L_7'/56\),
with \(\deg S\le3\), not necessarily zero.

For each of the eight fixed ordinary clocks take the
physical normalized ordinary functional \(t_C\) on
\(D_\infty\). It reads \(1\) on the local unit and
kills \(w,U_f\); this uses their localized ordinary
pairings. At the endpoints it is the ordinary literal
forward-origin and terminal evaluation, respectively.
Indeed the literal evaluations have those same reads,
and the terminal is still separated by the genuine
\(e_s\). For each true head label take its actual
head evaluation \(t_H\), with reads \((1,P(r),0)\)
on the same local trace. All its raw head evaluations
agree by disjointness. Their carrier cannot tie that
of \(t_C\): every other raw evaluation kills \(w\);
the common head evaluation reads \(w\ne0\).
These axes are genuinely independent, including when
a numerical ordinary clock also has a head. With
the two pure axes they exhaust dimension \(8+7+2=17\).

Greedy raw-prefix extraction and reconstruction as in
the [causal disjoint proof](../dirk14-m5-two-two-zero-pool-escaping-disjoint-exclusion/README.md)
now puts each \(t_C,t_H\) at its actual earliest carrier.
Distinct first carrier replacements preserve all prefix
spans, and every reconstructed raw input uses no later
retained coordinate. This proves triangularity of the
induced linear bank and its true intertwining through
\(E_8\). We use that causal construction only, not the
zero-pool head placement from that other argument.
Erase the silent retained pure coordinates and lift
back by the resulting \(L\); \(L-I\) takes values in the
actual invariant \(U_f\subset F_5\) and commutes with
the clock. Then
\(\Theta=L(P(c)-v)\) is zero on all retained head and
silent axes, and has value \(P(r)\) at each scalar
clean of clock \(r\). The anchored shifts
\(C^j\Theta\) have true grade \(4+j\) for \(j=1,2,3\)
as upper bounds, since their correction lies in \(U_f\).
We make no assertion about \(\Theta\) itself in \(E_4\).

## 2. The first two proper cleans determine a fixed guarded quartic

Since \(P\) has degree at most four and six distinct
proper Lobatto labels exist, at least two proper
cleans have nonzero \(P\). Let \(a,b\) be the first
two such **actual chronological** carriers. The genuine
grade-seven zero-model commutator \(CA-AC-A^2\) on
\(C\Theta\) gives zero at clean \(a\). This first
nonzero input has commutator read equal to negative
diagonal square times \(aP(a)\ne0\), so the true
calibrated diagonal vanishes. Use \(C(C-a)\Theta\)
for the analogous first pivot at \(b\). Its genuine
grade-eight commutator is zero at the earlier actual
\(a\), kills its sole \(H_8\) scalar coefficient by
\(H_8(a)\ne0\), and thus gives the same zero-diagonal
conclusion at \(b\). These are true commutators only
through \(E_8\). The grade-eight advances of \(C^3\Theta\)
and \(C^2(C-a)\Theta\) have the same scalar leakage
\(\lambda H_8\) since their difference is an advance
of a true grade-six input.

Consequently the five exact equations are
\[
 \begin{split}
 J[xP](a)&=J[x^2P](a)=0,&
 J[x^3P](a)+\lambda H_8(a)&=0,\\
 J[x(x-a)P](b)&=0,&
 J[x^2(x-a)P](b)+\lambda H_8(b)&=0.
 \end{split}
\]
If an earlier proper clean \(r\) with \(P(r)=0\)
precedes \(a\), all three \(a\)-type outputs are zero
at \(r\) as well by the genuine zero input prefixes.
The six equations at \((a,r)\) contradict the fixed
first determinant. If such an \(r\) is strictly between
\(a\) and \(b\), the two \(b\)-type equations apply at
\(r\), plus \(P(r)=0\). The resulting six rows with
the three \(a\)-type equations have nonzero determinant
too. Therefore \(a,b\) are the first two proper clean
carriers without qualification. The five displayed
rows for this ordered pair have rank five and their
cofactor line gives \(P,\lambda\) up to common nonzero
factor. The replay checks that this fixed \(P\) has
degree four, is squarefree, and is nonzero at every
Lobatto clock, including 0 and 1. From now on scale
\(P\) to monic; this harmless scalar choice does not
change any head/clean zero or degree bound.

At each actual head the terminal equation gives
\(G+SP=0\) with the **original** scale of \(S,P\).
Rescaling \(S\) inversely does not change the product.
The degree-at-most-seven polynomial \(G+SP\) is not
identically zero, since \(P\) is coprime to \(G\)
and cannot divide it. It therefore has exactly the
seven distinct head roots, up to nonzero scale,
and their full monic hull \(K_*\) satisfies
\[
                     K_*(\rho)\ \propto\ G(\rho)
                            \quad(P(\rho)=0).
\]
The common proportionality is nonzero; there is
no assumption that a head lies at a \(G\)-root.

## 3. Fixed head-only cardinal reads force exactly four heads before a

For scalar \(p\) of degree at most six use the actual
input \(L(p(c))\), whose error to \(p(c)\) is in \(U_f\)
and advances into \(F_6\). Each actual clean still reads
\(Jp\), and silent taps are zero for this input. The
corrected headed inputs \(C^j L(v)\), \(j=0,1,2\), also
have pure advances through grade seven: their differences
from \(C^jv\) stay in \(U_f\) by invariance. They are
zero at clean inputs and agree on the head inputs with
\(P(c)c^j\) up to the same fixed nonzero normalization.
At actual clean \(a\) the scalar sources are the literal
0, current \(a\), and the earlier true heads; at \(b\)
the scalar sources are \(0,a,b\) and its earlier heads.
When a head shares any of those numbers it remains a
distinct chronological class. On \(P P_1\) at \(a\)
and \(P P_2\) at \(b\), the headed advance is zero,
so the clean taps are uniquely fixed by these clock
Vandermondes.

At \(a\) the signed interpolatory integral on
\(\{0,a\}\cup\{P=0\}\) through degree five extends to
six because \(J[x(x-a)P](a)=0\).
At \(b\) the interpolatory integral on
\(\{0,a,b\}\cup\{P=0\}\) already has degree six.
These grids may be used over a splitting field of
\(P\); a root of \(P\) is not asserted real or an actual
stage. The other four (head-only) cardinal weights
\(\zeta_\rho^a,\zeta_\rho^b\) therefore represent the
separated actual headed measures through degree six.
Set
\[
       U_a(\rho)=1/[\zeta_\rho^a P'(\rho)],
              \qquad\deg U_a\le3 ,
\]
which is nonzero at each omitted root by the replay.

Let \(K_m\) be the monic hull of the \(m\) distinct
head labels strictly before \(a\).
If \(m\le3\), its products with the four omitted
cardinals have degree at most six and force
\(K_m(\rho)=0\) at the omitted roots, impossible.
If \(m=7\), the true \(C\Theta\) advance is zero on
all seven earlier head rows. As its grade-six
error there is \(P T_2\) with \(\deg T_2\le2\),
the degree-at-most-six polynomial \(J[xP]+PT_2\)
would be identically zero. The replay excludes
\(P\mid J[xP]\). Thus \(4\le m\le6\).

For these \(m\), the true head tests \(K_m P_{6-m}\)
at \(a\) put its four omitted values on the barycentric
nullspace
\[
        K_m(\rho)=U_a(\rho) L_{m-4}(\rho),
                     \quad \deg L_{m-4}\le m-4 .
\]
The genuine \(C\Theta,C^2\Theta\) advances are both
zero through the strict prefix before \(a\).
Their two head equations on every earlier head
are \(J[xP]+P T_2=0,\ J[x^2P]+P T_3=0\)
with degrees two and three for the \(T\)'s.
Thus those polynomials are divisible by \(K_m\).
Reduce the two quotients on the four omitted roots.
The fixed remainders
\[
      F_2=[J[xP]/U_a\bmod P],\qquad
      F_3=[J[x^2P]/U_a\bmod P]
\]
are \(L_{m-4}\) times polynomials of degrees at most
\(6-m\) and \(7-m\), respectively, as actual equalities
of polynomials (total degrees at most two and three).
The replay gives degree-two leading coefficient
nonzero for \(F_2\) and \(\gcd(F_2,F_3)=1\).
Thus \(L_{m-4}\) is constant nonzero and the factor
of degree at most \(6-m\) has degree two;
this forces \(m=4\).

Write its earlier hull \(K_a\). Its omitted values
are one common nonzero multiple of \(U_a(\rho)\).
Since \(K_a K_c=K_*\) with the monic hull \(K_c\)
of the other three chronologically later head labels,
\(K_c\) is the fixed cubic obtained by monic normalization
of \([G/U_a\bmod P]\). This is an exact complement by
actual first head carriers, not numerical order.
The leading coefficient guard is replayed.

## 4. None of the four actual second-clean head counts is possible

For a scalar polynomial \(Q\) use the fixed omitted
functional
\[
            {\cal M}(Q)=\sum_\rho\zeta_\rho^b U_a(\rho)Q(\rho),
                         \qquad \mu_i={\cal M}(x^i).
\]
Let \(n\) be the number of head labels strictly before
the actual second clean \(b\). It includes the four
from \(a\). Each chronology below uses only actual
strict prefixes.

* \(n=4\): the genuine degree-six tests \(K_a P_2\)
  require \(\mu_0=\mu_1=\mu_2=0\), false.
* \(n=5\): the new head factor is \(x-r\) for one
  distinct later label. The actual hull and its
  degree-six shift require \(\mu_1=r\mu_0\),
  \(\mu_2=r\mu_1\). The fixed Hankel determinant
  \(\mu_0\mu_2-\mu_1^2\) is nonzero.
* \(n=6\): the added monic quadratic is \(K_c/(x-z)\),
  where \(z\) is the remaining true root of \(K_c\).
  The paid degree-six hull test needs
  \[
  \mu_0 z^2+(\mu_1+k_2\mu_0)z+
                  \mu_2+k_2\mu_1+k_1\mu_0=0,\quad
                    K_c=x^3+k_2x^2+k_1x+k_0.
  \]
  Its gcd with \(K_c\) is one by the replay.
* \(n=7\): no grade-seven head-hull test is owed.
  Instead \(C(C-a)\Theta\) is a genuine grade-six
  source with zero input throughout the strict prefix
  before \(b\). Its grade-seven output must vanish on
  all seven head axes. Thus
  \(J[x(x-a)P]+PT_3\) is a scalar multiple of the whole
  degree-seven hull \(K_*\). On dividing out its allowed
  remainder this says \([J[x(x-a)P]\bmod P]\) is
  proportional to \([G\bmod P]\). The fixed replay
  disproves even this coefficient rank condition.

Finally when \(f_4=3\) the genuine fourth saturates
\(F_4=U_f+\mathbb R w\). For each clock-local \(u\in U_f\),
the terminal-zero products \(u w\) and \(u U_f\) are
true grade at most eight. Their scalar line vanishes
at the literal terminal. Their possible quartic head
component vanishes on at least six other head labels,
so these products are in \(U_f\). Real orthogonality
then gives \(uw=0\) by
\(\langle uw,u'\rangle=\langle w,uu'\rangle=0\)
for every \(u'\in U_f\). This is the required disjointness
and closes that rank in the stated \(\gamma=0\) scope.

## Replay and exact boundary

~~~sh
bash replay.sh
lean -j1 M5GammaZeroDisjoint.lean
sha256sum -c SHA256SUMS
~~~

RK_M5_INPUT_ROOTS resolves the direct dependencies.
All 30 ordered proper-root pairs are covered at each
of four complete split places of \(D\), verifying
integral normalization, fixed inverses in the quartic
quotient, remainders, degrees and gcds.
No splitting choice of \(P\), no unknown stage label
and no free tableau parameter is used in the
arithmetic. For the \(F_2,F_3\) gcd it is enough that
\(F_2\) has true degree at most two from the actual
fits and unit tested degree-two leading coefficient;
it can be made monic at the place. The other gcd
uses the guarded monic \(K_c\). Thus any actual common
root reduces in some residue extension, impossible.
Lean checks only the scalar complement, barycentric
product-degree consequence and cleared moment
algebra. The chronology is the mathematical argument
above, not a Lean proof of all rooted conditions.
