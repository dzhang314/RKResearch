# Real DIRK14 disjoint invariant quintic: a true grade-six clean profile closes every nonidentity remainder

**Scope.** Real ordinary width-19 order-14, \(C(2)\),
literal-terminal-one full-\(E_{11}\) \(M_5\) chart,
\((k,z_{\rm core})=(2,1), f_5=3\), nonzero numerical \(q\)-pools,
actual local cubic \(h=\mu H\ne0\), \(Hw=0\), and constant
fourth factor \(v=w\). Assume the remaining ordinary invariant
condition \(bw\in U_r\), \(\deg P=5\) in \(w^2=wP(c)\),
\(P(0)\ne0\), and nonidentity terminal remainder
\(\Delta=G+SP=T K\), with \(0\ne T\in\mathcal P_1\).
This closes **both** reverse \(M_4\) flags, including a
genuinely nonconstant affine \(T\), with no condition
on the root of \(T\). The fourth factor itself is still constant;
this is not a result for an affine forward factor.

## 1. The actual clean grade-six shadow

By the [ordinary geometry](../dirk14-m5-disjoint-local-short-fourth/README.md)
there are eight distinct head clocks with monic hull \(K\), eight
literal clean Lobatto classes with positive ordinary class weights,
and one mask class. Their full numerical class space is \(B_\infty\)
of dimension 17. The physical head amplitude is the single nonzero
value \(w=P(c)\) at every head clock; in particular \(P,K\) are
coprime. Define \(\Theta=P(c)-w-P(\tau)H\), true grade five,
clean-only with model \(P\). The mask is supported at its one
clock \(\tau\ne0\). Divide the ordinary polynomials
\[
                 K=P L_3+U,\qquad \deg L_3=3,\ \deg U\le4.
\]
Then \(U\ne0\), since \(P,K\) are coprime. The actual
\[
                    Z=U(c)+wL_3(c)-U(\tau)H
\]
is a genuine grade-six **clean-only** vector of model \(U\):
\(wL_3(c)\in F_6\), the head value is \(K=0\), and the mask
value is zero. The actual terminal remainder gives the
polynomial relation
\[
                  G=T U+P V_2,\quad V_2=T L_3-S .
\]
Here \(\deg V_2=2\), since \(\deg(TU)\le5\) and \(G\)
has degree seven. This calculation does not assign
true grade to the head-hull evaluation \(K(c)\) itself.

Let \(a,b,c_3\) be the first three proper clean clocks in
actual first-representative forward order. If \(P(a)=0\),
then \(T(a)=0\): \(G(a)=P(a)=0\) and \(K(a)\ne0\).
Thus \(T=t(x-a)\) with \(t\ne0\). In this case use the
genuine grade-six input \(\Phi=C\Theta\), with scalar model
\(F=xP=x(x-a)Q,\ Q=P/(x-a)\) quartic. This input is clean-only
and vanishes on all rows at 0 and at clean \(a\).
For every fixed proper \(r\ne a\), \(T(r)\ne0\) and \(P(r)\ne0\);
otherwise \(G(r)=P(r)=0\) forces a head where \(P\) vanishes.
The \(\pi q\) residue from \(\eta/(PK)-\eta T/(PG)\)
then gives the clean value
\[
                             W_r=-\eta t/[Q(r)G'(r)] .
\]
The head term, if a head shares that clock, is its own
actual nonzero class residue by \(qw\) barycentric
and \(w=P\). No argument at the excluded clock \(a\)
is needed to derive the proper ratios used below.

If \(P(a)\ne0\), choose two scalar constants \(\alpha,\zeta\)
so that
\[
       \Phi=Z-(\alpha+\zeta C)\Theta\in E_6,\qquad
       F=U-(\alpha+\zeta x)P
\]
has \(F(0)=F(a)=0\). This is possible because \(P(0),P(a)\ne0\)
and \(a\ne0\). Again \(\Phi\) is literal clean-only. Its model
\(F\ne0\): \(U\) is a nonzero polynomial of degree at most four
and is not any nonzero affine multiple of the quintic \(P\).
Write \(F=x(x-a)Q,\ \deg Q\le4\). The same terminal relation is
\[
       G=T F+P\big(V_2+T(\alpha+\zeta x)\big).
\]
The quadratic in parentheses vanishes at \(0,a\), by the
two paid clean zeros and the nonzero \(P\) values there.
It is therefore \(\gamma x(x-a)\) for some constant \(\gamma\).
Consequently we have the two actual polynomial identities
\[
 G=x(x-a)(TQ+\gamma P),\qquad
 S=T(L_3+\alpha+\zeta x)-\gamma x(x-a).                              \tag{1}
\]

If \(\gamma=0\), then \(G=T F\) forces \(T\) to be affine
nonconstant, since \(F\) has degree at most six. Its root \(u\)
is a simple root of \(G\) different from \(0,a\), because
\(F(0)=F(a)=0\) and \(G\) is squarefree. Thus \(u\) is another
proper fixed Lobatto root, and \(F\) is a nonzero scalar
multiple of \(xD/(x-u)\), supported as a clean profile only
at \(u\) and the terminal. In the entire physical prefix
through \(i_a\), \(\Phi\) is literally zero: \(a\) is the
first proper clean, and the heads and mask always vanish
on \(\Phi\). Therefore \(A\Phi\) at that row is zero.
Its grade-seven primitive is exact on that clean row, so
\(JF(a)=0\), a contradiction to the
[fixed unequal-center primal contact](../dirk14-m5-disjoint-identity-quintic/README.md),
§2 and §4: every \(J[xD/(x-u)](a)\) at distinct proper
fixed \(u,a\) is nonzero. No division by an unknown moving
\(u\) is used.

## 2. Exact clean residue at and away from the joint root

Now take \(\gamma\ne0\) in (1). For every fixed proper \(r\ne a\),
\[
                         W_r=\eta\gamma/[Q(r)G'(r)]\ne0.           \tag{2}
\]
To verify it, if \(T(r)\ne0\), then \(P(r)\ne0\) since
\(G+SP=TK\) and a head cannot be a zero of \(P\).
Equation (1) gives \(T(r)Q(r)+\gamma P(r)=0\), so \(Q(r)\ne0\).
In the actual Cauchy transform
\(\eta/(PK)-\eta T/(PG)\) the first residue at \(r\), if
present, belongs precisely to the head class, because
its \((qw)\)-pool is \(\eta/K'(r)\) and \(w=P(r)\).
Subtract it to obtain the clean value (2).

If \(T(r)=0\), then \(P(r)=0\) by the same identity and
\(\gamma\ne0\). There is no head class at \(r\) and \(K(r)\ne0\).
The **actual** clean model gives
\[
        r(r-a)Q(r)=F(r)=U(r)=K(r)\ne0,\qquad
                         S(r)=-\gamma r(r-a).
\]
Now take the residue of the original transform
\(-\eta S/(G K)\) at the simple fixed zero of \(G\).
It is \(-\eta S(r)/(G'(r)K(r))=\eta\gamma/[Q(r)G'(r)]\),
again (2). This verifies the same ratio at a coincident
root \(T=P=G=0\) without dividing by \(P(r),T(r)\)
or assuming the zero of \(P\) has multiplicity one.
The mask is separately \(q\)-silent by its true mask direction.
Together with the \(P(a)=0\) case in §1 this means that, in
all remaining cases, the first four proper reflected clean
ratios normalize to
\[
                      V_i=Q(1-y_i)G'(1-y_i)\beta_{1-y_i}\ne0,
\]
up to one nonzero common factor. Those four fixed labels
are all different from \(a\), since \(a\) is the last
proper clean retained in reverse order. The literal origin
is retained at the absolute last reverse row. The terminal
and mask are \(W\)-silent; each head \(W\ne0\) by its \(qw\)
barycentric pool and single nonzero \(w\)-amplitude.

## 3. The actual forward grade ledger is precisely the previous arithmetic grammar

In both constructions \(\Phi\in E_6\) is clean-only, vanishes
at \(0,a\), and has scalar \(F=x(x-a)Q\).
Every physical entry up to and including the first \(a\)-row
vanishes. Its actual \(K_A\Phi\in F_8\) is zero there, killing
the sole scalar \(H_8=L_6+L_7\) line on the clean classes.
At the first clean \(b\)-row this refunds its diagonal if
\(\Phi(b)\ne0\) by the literal pivot-square identity. If
\(\Phi(b)=0\), its primitive value is already zero, because
\(\Phi\) has vanished on the full prefix through that row.
In both cases \(A\Phi\) and \(A(C\Phi)\) vanish at \(b\),
and also at \(a\) by prefix causality. Their true grade-seven
and grade-eight errors give
\[
 JF(a)=JF(b)=0,\qquad
 J[xF](a)+\lambda H_8(a)=J[xF](b)+\lambda H_8(b)=0 .                \tag{3}
\]
These are exactly the four homogeneous contact rows of the
[nonzero constant remainder arithmetic](../dirk14-m5-disjoint-invariant-quintic-constant-remainder/README.md)
on \((Q,\lambda)\): its third row differs only by the already
zero \(a JF(a)\). No fictitious degree-four stage contrast is
used here. The actual third input \((C-b)\Phi\in E_7\)
clears the full strict prefix before \(c_3\). If its literal
\(F_9\) commutator has zero value there, the pivot refunds
(or the pivot input was already zero), and the true fifth
contact is \(J[(x-b)F](c_3)+\lambda H_8(c_3)=0\).
The highest primitive has the same leakage coefficient
because the input differs from \(C\Phi\) through true grade six.

If this refund fails, the same actual grade-nine correction
argument applies: for \(M_4=U_r\) the two anchored pure clean
lines \(L_6+L_7,L_5-L_7\) and two earlier proper zeros force
the refund. For unmatched \(M_4\), \(bw,bH\in\mathbb R d\)
and constant class amplitudes imply that all nonclean raw
ordinary weights are in \(\mathbb R d\). The effective
extra local axis in \(b-\widehat\beta\) therefore sits at
a fixed clean \(\sigma\ne1\), where \(\widehat\beta\)
is the actual earliest-representative insertion. The actual
\(d\) kills \(F_9\). Correcting the clean scalar sample at
\(\sigma\) restores all pure moments through four; when
\(\sigma\) is outside \(\{0,a,b,c_3\}\) it leaves the
anchor and three pivot samples unchanged, forcing the
refund. Accordingly a nonrefunded third has
\(\sigma\in\{0,a,b,c_3\}\). This is the precise physical
escape premise used by the binary arithmetic, not an
assumption that \(M_4\) equals a numerical subspace.

## 4. Exact closure and dispatch

For the five-row case the forward cofactor of (3) and the
fifth contact fixes \(Q\) projectively; with the four
true ratios of (2) or §1, the two paid reverse nodal
advances and the first-four mixed read exclude it.
For the four-row case the same binary perturbation
pivots are paid, and the nonrefund limits the local
reflected correction clock to \(u=1-\sigma\in\{1,y_4,y_5,y_6\}\).
The exact two-head remainder guard, no-head mixed guard
and one-head homogeneous residuals from the preceding
constant-remainder certificate therefore apply unchanged
to (3). The reflected proof uses precisely the actual
causal reverse-last quotient, the advance \(M_5\to M_6\)
on \(W,yW\) and the true scalar degree-five/six primitive
caps \(W\mathcal P_2,W\mathcal P_3\) after the local
erasure. They hold here independently of \(T\) and
of numerical clean/head coincidences. Nothing is
inferred by specializing an unknown root of \(T\).

This closes the entire nonidentity \(P(0)\ne0\) quintic.
Together with the previously frozen \(P(0)=0\) quintic,
the invariant identity quintic, the no-ordinary-head
payment and the quartic-or-lower exit, this is the
**complete constant fourth factor** branch in the stated
\((k,z_{\rm core})=(2,1), f_5=3\) local disjoint cell with
nonzero numerical \(q\)-pools. It does not exclude its
genuinely affine fourth factors, saturated \(f_5\), or
other rank shapes, and does not change the unrestricted
width-19 bound.

## Replay

~~~sh
bash replay.sh
lean -j1 CleanReduction.lean
sha256sum -c SHA256SUMS
~~~

The shell byte-pins and reruns the fixed unequal-center
contact and the complete fixed/binary constant-remainder
arithmetic. The scalar module independently checks the
cleared joint-root residue: it never divides by \(P(r)\)
or \(T(r)\). The actual grade and chronology transfer is
mathematical, not an unconditional native stage theorem.
