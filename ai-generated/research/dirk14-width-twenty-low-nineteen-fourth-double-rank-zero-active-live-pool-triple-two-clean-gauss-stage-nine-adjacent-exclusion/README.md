# Adjacent proper cleans are impossible in the stage-nine Gauss single-repeat leaf

**Theorem.** In the original real width-twenty DIRK14 tuple
\((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\),
\(\dim U=0,\ f_5=3\), take strict cyclic \(R=\operatorname{supp}\xi\),
hidden cubic, a live signed pool at an actual affine \(M_2\)
zero triple, and two ordinary exterior cleans with the literal
unweighted exterior ghost. In the exact fixed Gauss residual
physical order \(i,j<a<t<\omega\) (unweighted pole peers
\(i,j\), proper cleans \(a,t\), weighted pole \(\omega\)),
suppose \(a\) is physical stage nine and only the pole pair
repeats in its inclusive prefix after separating the pure
axis \(s\). Then \(t\) cannot be stage ten. This excludes no
stage-nine three-repeat leaf or single-repeat leaf with
\(t\ge11\).

## 1. Third, adjacent, original quadrature read

Use the [affine pencil](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-two-clean-gauss-stage-nine-pencil/README.md).
The four early off-pole \(R\) clocks in the prefix at \(a\)
have monic hull \(W_4\). Write
\[
 \widetilde W=W_4/u=P+X(X-a)S_2,\quad u\ne0,\quad S_2\ne0 ,
 \qquad \deg S_2\le2 .
\tag{1}
\]
In particular \(\widetilde W(0)=P(0)\) and
\(\widetilde W(a)=P(a)\). The actual grade-four mask \(M\)
is \(P(c)-v\) cleared at \(s\) by the true \(e_s\in F_3\);
it cancels on the off-pole \(R\) raws. Both paid first-clean
moments are
\[
    \int_0^a X(X-a)(X-\rho) S_2(X) L(X)\,dX=0
                   \qquad(L\in\mathcal P_1).
\tag{2}
\]

Assume for contradiction that \(t\) is stage ten.
Its inclusive original prefix, normalized by the
proper nonzero clock \(t\), with output row \(A_{t,\cdot}/t\),
is fully rooted order seven. Indeed \(F_7\) vanishes at the
actual exterior \(t\), so the original advance of each tree
of size at most seven gives its exact scalar value there.
Lower triangularity and homogeneous scaling give the
stated normalized tableau, as paid for \(a\) in the
[prefix proof](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-two-clean-gauss-prefix-floor/README.md#2-the-true-inclusive-order-seven-prefix-and-the-rank-obstruction).
Its scalar quadrature is exact only through degree six,
and that is all we use. The actual output tap \(A_{t,s}=0\)
because \(A e_s\in F_4\) is pure and vanishes at \(t\).

The degree-six polynomial
\((X-t)(X-\rho)\widetilde W(X)\) can be tested against
the actual row-\(t\) quadrature in original clock units.
In this prefix there are no newly intervening rows between
\(a\) and \(t\): the off-pole \(R\) inputs are exactly the
four roots of \(W_4\). They vanish in this test, as do
both earlier pole raws by the factor \(X-\rho\), and
the receiver \(t\) by \(X-t\). A possible equality of
one of the four earlier off-pole clocks with numerical
\(t\) is harmless; that actual row is zero by both
guards. The \(s\) term has its original zero tap.
Hence the only surviving actual inputs in the
quadrature are \(O,a\).

Independently apply \(A\) to the true grade-six input
\((C-tI)(C-\rho I)M\), at the actual row \(t\).
It has scalar model \((X-t)(X-\rho)P\), and the
grade-seven error is zero at \(t\). Again only
\(O,a\) contribute: off-pole \(R\) cancel in \(M\);
the factors clear the whole pole triple and the actual
receiver, and \(s\) was cleared by its pure axis.
The two \(O,a\) inputs agree with those of the
quadrature test because of the endpoint matches in (1).
Subtracting these original reads and then (2) with
\(L=X-t\) gives
\[
     \int_a^t X(X-a)(X-\rho)(X-t)S_2(X)\,dX=0 .
\tag{3}
\]
No division by the \(t\) diagonal or by a value of
\(S_2\) has occurred.

## 2. Exact Jacobi moment and its scalar reduction

Put \(r=\rho/a,\ \tau=t/a\); both are nonzero and
\(\tau\ne1\) because the proper nominal Gauss clocks
are distinct. In \(Y=X/a\), the pencil gives
\[
    (Y-r)S_2(aY)=\lambda [J_2(r)J_3(Y)-J_3(r)J_2(Y)],
                         \qquad \lambda\ne0 ,
\]
with the monic orthogonal polynomials for weight \(Y(1-Y)\)
on \([0,1]\)
\[
 J_2=Y^2-Y+\tfrac15,\qquad
 J_3=Y^3-\tfrac32Y^2+\tfrac9{14}Y-\tfrac1{14}.
\]
Dividing the rescaled (3) by \(a^5\lambda\), the condition
is the integral from \(1\) to \(\tau\) of
\[
          Y(Y-1)(Y-\tau)\,[J_2(r)J_3(Y)-J_3(r)J_2(Y)] .
\]
With \(Y=1+(\tau-1)z\) this is \(-(\tau-1)^3\) times
the corresponding weighted difference of
\[
  U_j(\tau)=\int_0^1 z(1-z)(1+(\tau-1)z)
                               J_j(1+(\tau-1)z)\,dz .
\]
The oriented substitution is valid even if \(\tau<1\).
Writing \(w=(\tau-1)z\), the two products
\((1+w)J_j(1+w)\) are
\[
 \tfrac15+\tfrac65 w+2w^2+w^3,\qquad
 \tfrac1{14}+\tfrac57w+\tfrac{15}7 w^2+\tfrac52 w^3+w^4 .
\]
Using \(\int_0^1 z^{k+1}(1-z)\,dz=1/((k+2)(k+3))\)
gives \(U_2=\tau^3/30\) and
\(U_3=\tau^3(2\tau-1)/84\). Since \(\tau\ne0\),
the condition reduces to
\[
  14J_3(r)=5(2\tau-1)J_2(r),\qquad
              r(7r^2-8r+2)-\tau(5r^2-5r+1)=0 .
\tag{4}
\]
No division by \(J_2(r)\) or \(J_3(r)\) is used.

## 3. The actual distinct Gauss labels cannot satisfy (4)

Only the scalar algebraic identity (4) is reduced locally;
none of the unknown real tableau entries or four early
off-pole clocks is put in a local field. The centered
noncentral Gauss roots solve the
[Eisenstein sextic](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-two-clean-reverse-complete/README.md#2-the-six-noncentral-gauss-receivers)
\(G(Y)=429Y^6-693Y^4+315Y^2-35\).
Embed its rational splitting field at \(7\) and choose
one fixed noncentral root \(\pi\).
The Eisenstein extension \(\mathbb Q_7(\pi)\) has degree
six and residue \(\mathbb F_7\).
Use the normalized valuation \(v_\pi(\pi)=1\), \(v_\pi(7)=6\).
The monic \(G(\pi Y)/(429\pi^6)\) has middle coefficients
\(b_4,b_2\) of respective orders \(4,2\);
its constant is \(-1-b_4-b_2\) since \(G(\pi)=0\).
The reduction is \(Y^6-1\), with six distinct nonzero
roots in \(\mathbb F_7\).

For each of these residues choose its sixth-root
Teichmüller lift \(\mu\in\mathbb Z_7\). The scaled
polynomial at \(\mu\) is
\(b_4(\mu^4-1)+b_2(\mu^2-1)=O(\pi^2)\);
its derivative is a unit. Hensel gives the corresponding
scaled root \(\mu+O(\pi^2)\) in \(\mathbb Q_7(\pi)\).
Thus all six actual centered roots have expansions
\(\pi\mu+O(\pi^3)\) with distinct residues \(\bar\mu\).
The central root is exactly zero and uses \(\mu=0\).
It follows for each shifted Gauss clock \(d\) that
\[
             d=(1+\pi\mu_d+O(\pi^3))/2 .
\]
All clocks are units; differences of distinct Gauss
clocks have order exactly one. This uses a common
\(\pi\) and lifts in the same unramified base field.

Let \(\epsilon=r-1=(\rho-a)/a\) and
\(\eta=\tau-1=(t-a)/a\); both have order one.
The second equation of (4) is
\[
 0=2\epsilon-\eta+8\epsilon^2-5\epsilon\eta
                             +7\epsilon^3-5\epsilon^2\eta .
\tag{5}
\]
Its linear part modulo \(\pi^2\) gives
\(2\bar\mu_\rho-\bar\mu_a-\bar\mu_t=0\).
The corresponding actual Teichmüller combination is
in \(7\mathbb Z_7\) (with the central lift allowed),
so
\[
       2\epsilon-\eta
       =\frac{2\rho-a-t}{a}
       =\frac{\pi(2\mu_\rho-\mu_a-\mu_t)}{2a}
                                  +O(\pi^3)=O(\pi^3).
\]
In (5) the remaining quadratic part is consequently
\(-2\epsilon^2+O(\pi^3)\), of exact order two since
\(2\) is a unit and \(\bar\mu_\rho\ne\bar\mu_a\).
The higher terms have order at least three. This
contradicts (5) and excludes precisely the proposed
physical stage-ten adjacency. No field search or
numerical replay is used.
