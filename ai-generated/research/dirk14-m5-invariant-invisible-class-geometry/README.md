# Real DIRK14 width 19: invariant invisible one-repeat geometry and clean pivot

Use the real literal-terminal-one C(2), full-\(E_{11}\) \(M_5\) rank chart \((14,15,17,18,19)\) for \(E_7,\ldots,E_{11}\), with \(k=1,z=2,\ F_4=U_f\), \(f_5=4\), actual reflected cubic \(0\ne d\in U_r\), and **nonzero numeric pooled \(q\)**. The [literal class proof](../dirk14-m5-invisible-class-reflected-contacts/README.md), §1, applies here: \(E_{10}=B_\infty=\operatorname{Ann}d\) consists of all class-constant values on eighteen literal classes, with one pair duplicated among nineteen physical rows. Their clock \(c\) is class-constant. We never identify their physical weights: if the later physical copy had \(b=0\), the known chronological fold contradicts the width floor, but here the copy is retained. This packet excludes the **unoverlapped coprime terminal face** and several narrower nonzero-weight-multiplier cases. It is not an exclusion of the whole invariant invisible chart.

Let \(D=L_7'/56,\ G=xD\), and write the true terminal identity
\[
             e_s=G(c)+u_s+w S(c),\quad u_s\in U_f,\quad \deg S\le3.
\]
The actual terminal \(e_s\) is a singleton with \(c_s=1,\ Ae_s=0\); at both physical endpoints \(U_f=w=0\), and the first forward row is zero. The fixed real Lobatto grid is \(\{0,1\}\cup D^{-1}(0)\) with its positive quadrature weights \(\beta_r\) exact through degree thirteen. A clean class has \(U_f=w=0\), so its clock is on this grid. There is at most one clean class per clock, by the full local trace of \(1,U_f,w\). A **mask** means one of the two disjoint true \(F_4\) indicators spanning \(U_f\). Their clocks are distinct and nonzero and their first representatives precede the first nonzero unmasked row by the [common invariant proof](../dirk14-m5-one-reverse-invariant-visible-exclusion/README.md), §1, before its visibility assumption.

## 1. The physical overlaps and the two signed pooled transforms

Here \(q\) is chosen orthogonal to \(U_r=\mathbb R d\) locally and takes equal physical values on a duplicated class. Denote the actual class sums of \(b,q\) by \(\bar b,W\); numerical pools further sum over equal clocks, possibly from different classes. At each mask \(H\), \(bH\in U_r\): the true \(F_4\) read gives \(bH\in M_4\), and locality rules out its \(q\)-polynomial component by the at least twelve nonzero numeric \(q\) pools. In particular **every mask class has ordinary sum zero**, even with a physical signed duplicate or an overlap of the mask and head.

The two actual \(F_5\) vectors \(w,Cw\) give \(bw,b(Cw)\in M_5=U_r+q\mathcal P_2\). Commuting the shift \(C\) with the local \(U_r\) part and comparing on the supported \(q\)-labels yields a single affine-or-constant polynomial \(B\), possibly zero, with
\[
               bw\in U_r+q B(c),\qquad \bar b_i w_i=W_i B(c_i)
                         \quad\text{on every literal class }i.    \tag{1}
\]
The second identity is after summation across repeated physical copies. It does not assert that individual ordinary weights on a mask are zero.

Precisely, an overlap \(Hw\ne0\) can occur at only one mask clock \(\tau\). Then the mask has exactly two literal amplitude classes (the local trace lies in \(1,H,w\)), both nonzero with distinct head values, since \(w\perp H\) in physical multiplicities. In particular the terminal identity on the two classes gives \(S(\tau)=0\). Their signed \(W\) values are opposite and both nonzero. Here is the latter guard: if the actual \(q(Hw)\) were zero, the localized true endpoint-zero \(F_9\) vector \(Hw\) would kill \(q\mathcal P_1\), as well as \(d\) by class constancy. Thus it belongs to the **numerical** \(B_9=\operatorname{Ann}(U_r+q\mathcal P_1)\) as well as to true \(F_9\). The grade-nine local refund in the [common visible proof](../dirk14-m5-one-reverse-two-forward-visible-escaping/README.md), §1, needs only these memberships: in the direct band its scalar part is proportional to \(x(1-x)J_5\), with \(J_j\) monic for \(x(1-x)\,dx\); multiplication by \(C-\tau\) and reduction of the terminal hull would force \(D\mid(x-\tau)J_5\) for a nonzero scalar coefficient. Pairing with \(J_4\) disproves that divisibility, since \(xJ_4\) is monic of degree five and pairs nontrivially with \(J_5\). The head part has degree at most five and vanishes on the other at least seven head labels, by local \(w\perp U_f\). Therefore the localized vector is in \(U_f\); since \(Hw\perp U_f\), this would make it zero. So \(q(Hw)\ne0\). As \(M_4=U_r+\mathbb R(qL)\) for a nonzero affine-or-constant \(L\), the actual \(F_9\) vector also gives \(L(\tau)=0\), and \(L\) must then be affine with only that root. The two opposite nonzero class weights follow from \(q(H)=0\) and \(q(Hw)\ne0\). Equation (1) additionally gives \(B(\tau)=0\) if \(B\not\equiv0\).

Write \(\mathcal Q,\mathcal W,\mathcal B,\mathcal B_0\) for the Cauchy transforms \(\sum_t \mathrm{pool}(t)/(z-t)\) of \(q,qw,b\) and the fixed Lobatto weights, respectively. The letter \(z\) here is a rational-function indeterminate, not a clock. From the actual terminal identity, the paid moments, and (1), we obtain
\[
 G(z)\mathcal Q(z)=-S(z)\mathcal W(z),\qquad
 G(z)(\mathcal B-\mathcal B_0)(z)=-S(z)B(z)\mathcal Q(z).             \tag{2}
\]
Indeed the first identity has zero residue at every occupied numeric clock: \(q_s=0,\ q\) pairs with each local component of \(u_s\) by zero. In the second, the local \(b\)-pool of \(w\) is \(B(t)q_{\rm pool}(t)\), the \(u_s\) pairing is zero, and \(b_s=\int G=1/56\) pays the fixed right endpoint weight. The other Lobatto weights lie on \(G=0\). The differences are pole-free and tend to zero at infinity: the actual scalar \(q\) moments vanish through ten, the \(qw\) moments through six, and \(\mathcal B-\mathcal B_0\) vanishes through scalar moment thirteen. Thus (2) is exact and does not assume signs of individual weights.

In particular \(S,\mathcal W\) are both nonzero since \(\mathcal Q\ne0\). Let \(J=\gcd(G,S)\) be monic of degree \(j\le3\), with \(G_0=G/J,\ S_0=S/J\). Let \(H_m\) be the monic hull of the \(m\ge8\) distinct actual head labels (some raw \(w_i\ne0\)). These labels are disjoint from the roots of \(G_0\): at such a root \(G=0,\ S\ne0\), hence all unmasked rows have \(w=0\); a mask there cannot overlap since that needs \(S=0\). Then
\[
       \mathcal W=U/H_m,\quad 0\ne U,\ \deg U\le m-8,\qquad
       \mathcal Q=-S_0 U/(G_0 H_m),\qquad
       \mathcal B-\mathcal B_0=S_0^2 B U/(G_0^2 H_m).               \tag{3}
\]
Zero pools may be present on the head hull, so no assertion of a reduced fraction is needed.

At a root \(r\) of \(G_0\), nonzero \(U(r)\) gives nonzero \(q\) on a unique clean class: any mask there is a single amplitude with zero \(q\), and no head is present. Equation (1) then forces \(B(r)=0\). Thus if \(B\ne0\), \(U\) vanishes at all but at most one of the \(7-j\) distinct \(G_0\) roots, and
\[
          m\ge14-j.
\]
If \(B\) has no root on \(G_0\), this strengthens to \(m\ge15-j\). In particular it strengthens whenever there is a mask overlap and \(B\ne0\), since \(B(\tau)=0\) while \(S(\tau)=0\) prevents \(\tau\) from being a \(G_0\) root. On the other side, there are at least four classes in addition to counting one per head label: two distinct endpoints and two masks if disjoint from \(w\), or the extra amplitude class of the single overlap and the other mask if there is an overlap. Thus \(m\le14\) and **\(B\ne0\) with \(J=1\) cannot overlap a mask**.

If \(B=0\), (2) gives the fixed Lobatto **pooled** ordinary rule. Equation (1) and the two mask reads show that each head or mask class has \(\bar b=0\). Thus all eight actual clean Lobatto classes are present and carry exactly \(\beta_r\). Without overlap there are two mask classes plus exactly eight unmasked head classes with eight distinct labels. With overlap there are three mask classes, seven unmasked head classes and exactly eight distinct head labels (including the one overlap label); no two of the unmasked head classes share a label or share the overlap label. In either case \(m=8,\ U=\eta\ne0\) is constant. Every individual unmasked head class then has \(W=\eta/(w_i H_m'(c_i))\ne0\). At any noncommon clean root \(r\) of \(G\) with \(S(r)\ne0\), the class \(W\) is \(-\eta S(r)/(G'(r)H_m(r))\), nonzero; at common labels one must instead use (3) and subtract any colocated head or mask class. A common root with no head has \(W=0\) on its clean class. These facts do not assume that every actual q-clean ratio has a polynomial model.

## 2. The no-overlap prefix and a true clean pivot

If neither mask overlaps \(w\), the [masked prefix theorem](../dirk14-m4-invariant-fourth-five-head/README.md), §§2–5, applies with precisely the same actual small linear bank: subtract \(\sum_i p(t_i) H_i\) from each scalar polynomial input at grade \(\max(4,\deg p)\), take the principal unmasked complement, and subtract the corresponding true core values before each further primitive. Since \(w=0\) on both masks, the scalar and head primitives through grade seven and the true commutator \(CA-AC-A^2\) give its listed caps from \(F_5=U_f+w\mathcal P_1,\ F_6=U_f+w\mathcal P_2,\ F_7=U_f+w\mathcal P_3\). The original actual repeated class has equal values on these tested inputs and outputs and can be compressed to its earliest representative **for this linear bank only**. The \(x=w=0\) rows are removable in this anchored bank; any active-zero rows are compressed by the head similarity described there. No \(E_9\) intersection, high visibility or ordinary support is imported from \(M_4\). All at least eight distinct head labels persist, so the first five retained rows exist and cannot include the true terminal.

That theorem forces either three active proper rows followed by an active zero, or four active proper rows followed by an unequal repeat of the fourth proper clock, with a zero fifth diagonal in the latter case. An unmasked active zero requires \(S(0)=0\) by the physical terminal equation; an unmasked complementary repeat with unequal \(w\) at a nonterminal proper label requires both \(S(t)=G(t)=0\). In either case a common root of \(S,G\) is an **actual active head label**, not just an unoccupied common polynomial root. Thus the no-overlap case with \(J=1\), or with all common roots head-silent, is impossible, regardless of \(B\).

An independent real clean pivot helps in the repeat case. Suppose \(t\) is a proper clean class and its actual \(W_t=0\). Its full class indicator \(e_t\) kills \(U_r+q\mathcal P_4=M_7^0\), so \(e_t+\gamma e_s\in E_6\) for some scalar \(\gamma\), by the definition of the literal terminal-zero cut in \(M_7^0\). Choose the true scalar model \(p\) of degree at most six. For any polynomial \(f\) of degree at most seven, the true paired weighted integral satisfies
\[
           \int_0^1 fp=b_t^{\rm class} f(t)+\gamma b_s f(1).
\]
By exact scalar Lobatto quadrature for degree at most thirteen and separation on its eight nodes, \(p\) vanishes at all other nonterminal Lobatto nodes, with \(\beta_t p(t)=b_t^{\rm class}\). At the actual clean class \(p(t)=1\) by the true \(F_6\) band. Thus \(b_t^{\rm class}=\beta_t\) and
\[
              p(x)=G(x)/[(x-t)G'(t)].
\]
At the earliest original representative of this clean class, \(A(e_t+\gamma e_s)\) has its one corresponding diagonal value, since the terminal column is zero and no earlier class member is present. The true grade-seven primitive and vanishing pure components at a clean class give exactly
\[
                   A_{ii}=\int_0^t G(x)/[(x-t)G'(t)]\,dx\ne0 .
\]
The fixed nonzero integrals are in the replay. In particular this lemma does not assume that all clean class weights are Lobatto, nor use a later signed copy as the pivot.

If the fifth repeat of the no-overlap bank is **clean** at the fourth proper clock \(t\), the original earliest clean diagonal is zero and so \(W_t\ne0\). Then (1) forces \(B(t)=0\). If \(B\) is nonzero constant this is impossible. If \(B\ne0\) is affine, its only root \(t\) is a common root of \(G,S\), hence no \(G_0\) root is available. The lower count now gives \(m\ge15-j\), whereas the two masks, two endpoint clean classes and the proper clean class at \(t\) give \(m\le13\). Thus \(j\ge2\) in that case; in particular the **nonzero \(B\), single common proper root, fifth clean** case is excluded. An unequal fifth repeat of two head amplitudes is not excluded by this pivot. The active-zero prefix, mask overlap, and remaining multiple-common-root cases retain the indicated guard and support counts rather than an unrestricted obstruction.

## Replay

Run `python3 -B replay.py`, `lean -j1 InvariantPools.lean`, and `sha256sum -c SHA256SUMS`. The pilot nonzero clean contact products are \(186362\) modulo \(202751\) and \(55135\) modulo \(202987\), on six distinct proper nodes each. Reduction preserves the fixed primitive and distinct-knot denominators. No actual physical weight, pole or head clock is reduced. The module-style Lean file checks scalar clearing identities only; the signed physical, stage flag and polynomial arguments are mathematical.
