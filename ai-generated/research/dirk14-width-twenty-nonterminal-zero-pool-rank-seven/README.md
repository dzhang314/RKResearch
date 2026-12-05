# Seven zero-pooled reflected quadratic labels require the extra seventh pure direction and a small fifth space

**Scoped result.** Use the original real width-20 ordinary lower triangular order-fourteen nonterminal rank tuple of the [cyclic ingress](../dirk14-width-twenty-nonterminal-rank-thirteen-cyclic-ingress/README.md): \(b_s\ne0,c_s\ne1,e_6=13,e_7=15,e_{11}=19\). Suppose every numerical pool of the genuine second reflected defect \(d=D_2\) is zero, and its actual numerical support has seven labels.

Then \(f_7=8\) and \(L_7(\mathbf c)\in F_7\), with \(f_5\le4\). The Legendre evaluation is not assumed nonzero (it can vanish if every actual clock is a Gauss root). These two restrictions hold with or without \(C(2)\), and without assuming all dirty blocks have two physical copies.

If \(C(2)\) fails, then \(f_4=3,f_5=4\) and the physical support is narrowed to the following alternatives:

* Four weighted clean rows at distinct numerical clocks, two literal joint ghosts and seven dirty pairs. Here \(F_3=K, F_4=K+\mathbb R w, F_5=K+w\mathcal P_1(C)\), with \(w\) having a nonzero dirty trace and zero at the cleans.
* At most one weighted clean row, five or six literal joint ghosts, \(F_4,F_5\subset K\). The dirties are seven pairs or six pairs and a single triple, with the exact census below.

Neither alternative is asserted impossible here. A related restriction on the eight-zero-pool case with \(f_7=7\) is also proved below.

## 1. The actual local zero-pool rank

Work in forward coordinates, so \(C=\operatorname{diag}(\mathbf c)\). The inherited adjoint bands can equivalently use \(C\) instead of the reflected clock \(Y=I-C\). For each numerical dirty label \(\xi\) write \(d_\xi\) for the restriction of \(d\) to the actual dirty coordinates at that clock, zero elsewhere. Let

\[
 W=\operatorname{span}\{d_\xi:\xi\text{ a dirty label}\},\qquad
 \tau_\xi(f)=\langle d_\xi,f\rangle .
\]

Each local vector is nonzero, their supports are disjoint, and each sums to zero. Thus \(W\) is clock-invariant, of dimension \(n\), the number of labels (here seven or eight). Its annihilator is \(W^\perp=\ker\tau\), also clock-invariant. On this true numerical label map \(\tau(Cf)_\xi=\xi\tau_\xi(f)\). No same-clock rows are merged as tableaux.

The inherited cyclic \(d\mathcal P_5(C)\subset M_7=\operatorname{Ann}E_6\) has dimension six and is contained in \(W\). For \(n=7\), in fact

\[
                        \dim(M_7\cap W)=6.
\tag{1}
\]

If the intersection were seven-dimensional, then \(M_7\subset W\). Perform the actual causal same-clock projection onto the earliest local \(d\)-pivots in reversed chronology described in §1 of the cyclic ingress. Its true degree-six scalar primitive error range belongs to \(\pi M_7+\pi NW\). Under the hypothetical containment, the first term is zero; and \(NM_6\subset M_7\), with actual \(M_6\subset W\) of dimension five, makes the second term have rank at most \(n-5=2\). The inherited three-detector proof requires at least three. This proves (1), including any allowed dirty triple or larger block.

Now \(\dim(E_6\cap W^\perp)=20-\dim(M_7+W)=12\). The genuine scalar space \(\mathcal P_6(\mathbf c)\) lies in \(W^\perp\) by the zero pools, has rank seven, and is direct from \(F_6\) by the paid real Gram. Since \(E_6=\mathcal P_6(\mathbf c)\oplus F_6\), it follows that

\[
             L=F_6\cap W^\perp\text{ has rank five},\qquad
                              \dim\tau(F_6)=1 .
\tag{2}
\]

For every \(f\in F_6\), the six known \(d\)-band annihilations say \(\sum_\xi \xi^j\tau_\xi(f)=0\), \(0\le j\le5\). On seven distinct labels this kernel has dimension one, and its nonzero vector is the barycentric vector \(1/V'(\xi)\), where \(V\) is their monic hull. Therefore a choice of \(h\in F_6\) outside \(L\) has nonzero \(\tau_\xi(h)\) on every label and \(\tau(h),\tau(Ch)\) are independent.

## 2. Why the seventh direction and the fifth deficit are forced

Suppose \(f_7=7\). The genuine \(F_7\) contains \(F_6+CF_6\), so its \(\tau\)-image has rank at least two by the preceding independent evaluations. Its kernel in \(W^\perp\) has dimension at most five and already contains \(L\). Consequently \(F_7\cap W^\perp=L\). The clock-invariance of \(W^\perp\) and \(CL\subset F_7\) imply \(CL\subset L\); hence the actual rank-five pure space \(L\) is clock-invariant.

Project \(L\) causally within original physical forward order by its same-clock earliest echelon pivots, just as the invariant pure projection in §2 of the cyclic ingress. It preserves the true scalar moments since \(b\) annihilates \(L\). Its genuine degree-six primitive error lies in the quotient \(F_7/L\), since the original error is in \(F_7\) and the correction uses \(AL\subset AF_6\subset F_7\). This range has dimension at most two, contradicting the same three-detector argument on the first three distinct nonzero retained base-live clocks. Thus \(f_7\ne7\); the true rank relation gives \(f_7=8\) and \(L_7(\mathbf c)\in F_7\).

For any \(f\in F_5\), the genuine product with \(E_6\) lies in \(E_{11}\) and is killed by \(d\). In particular its local \(\tau\)-values annihilate all scalar powers through degree six. On seven distinct labels they are identically zero by Vandermonde. Thus \(F_5\subset W^\perp\). If \(f_5=5\), its next actual pure rank six is a single gain. An invariant \(F_5\) would demand two outgoing directions: project it causally and use the first two distinct nonzero retained base-live labels \(a,t\), scalar inputs \(x(x-a)(x-t)P\), \(\deg P\le1\), and their two independent primitive values through degree five. A rank-one error cannot attain them. Hence \(F_5\) is noninvariant and \(F_6=F_5+CF_5\subset W^\perp\), contradicting (2). This proves \(f_5\le4\) for all zero-pool seven-label charts.

## 3. Non-\(C(2)\) physical alternatives

Now assume \(C(2)\) fails, so \(f_3=2\) by the genuine grade-six forward cap. The strict pure growth and the proved \(f_5\le4\) give \(f_4=3,f_5=4\). The fourth is noninvariant by the actual two-detector argument at grade four, since its next gain is one. Thus \(F_5=F_4+CF_4\).

Write \(K\) for the literal joint-zero coordinate space, \(k=\dim K\), and let \(m\) count actual weighted clean rows. The inherited entire \(F_3\) is jointly silent, so \(k\ge2\). Since seven zero-pooled dirty labels require at least fourteen physical dirty rows, \(k+m\le6\).

If \(m=4\), the count forces \(k=2\) and fourteen dirties, hence two physical coordinates per dirty label. We have \(F_3=K\). Choose \(w\) in the true fourth space outside \(K\), cleared on its two literal axes. Then \(F_4=K+\mathbb R w\) and its clock advance gives \(F_5=K+w\mathcal P_1(C)\). The inherited at-most-three-clean-label quartic gate would force \(F_4\subset K\), impossible. Hence all four actual clean rows are at distinct numerical labels. The true products \(d\odot w=dP_4(C)\) and \(b\odot w=dQ_2(C)\) give \(w=0\) at every weighted clean and \(w_i=P_4(c_i)\) at each dirty row, with \(P_4\ne0\), \(\deg P_4\le4,\deg Q_2\le2\). The polynomial cannot be zero because otherwise both pointwise products vanish and \(w\in K\). This treats the literal invariant cubic only as a genuine two-axis space, **not** as an impossible invariant third-grade flag.

If \(m\le3\), the actual fourth is jointly silent by the inherited gate, and \(F_5=F_4+CF_4\subset K\) as well. Hence \(k\ge4\). Equality would make \(F_5=K\) with \(f_4=3\), contradicting the literal two-debut test: on the two first distinct nonzero exterior labels \(a,t\), use the mask vector equal to \(p(\mathbf c)\) on \(K\) for \(p=x(x-a)(x-t)P\), \(\deg P\le1\), zero off it. This agrees with the true scalar input through their prefix; the grade-five primitive error is supported on \(K\), giving two independent output values, although those outputs of \(A|K\) kill the true codimension-one \(F_4\). Thus \(k\ge5\), \(m\le1\). Counting all physical rows, the only possibilities are

| Literal ghost rows \(k\) | Weighted clean rows \(m\) | Dirty rows and blocks |
| ---: | ---: | --- |
| 6 | 0 | 14, seven pairs |
| 5 | 1 | 14, seven pairs |
| 5 | 0 | 15, six pairs and one triple |

The alternatives \(m=2,3\) (and \(m>4\)) are impossible; no restriction on signs or the support of a nonzero residual covector within the remaining triple has been assumed.

## 4. The related eight-label restriction when \(f_7=7\)

For eight zero-pool labels, let \(a=\dim(M_7\cap W)\in\{6,7\}\). The rank calculation above gives \(\dim(F_6\cap W^\perp)=a-2\), \(\dim\tau(F_6)=8-a\). If \(a=7\), the latter rank is one. Its nonzero vector annihilates moments through degree five and thus has at least seven nonzero coordinates; again its clock multiple is independent. If \(f_7=7\), the same rank-five invariant \(L\) contradiction in §2 applies. Therefore in this eight-label unit-seventh case \(a=6\), \(L\) has rank four, and \(\tau(F_6)\) is the whole two-dimensional nullspace of moments through five on the eight labels. Its vectors are precisely the barycentric vector times affine polynomials, by leading coefficients of Lagrange interpolation and dimension. Taking their clock multiples in \(F_7\) gives rank at least three, so \(F_7\cap W^\perp=L\) at \(f_7=7\). Hence \(L\) is again invariant, now rank four. It is the maximal invariant subspace of \(F_6\): the image under \(\tau\) of any invariant subspace is itself invariant under the diagonal clock on the distinct labels. A nonzero such image would contain a nonzero vector supported at just one numerical label by spectral interpolation, contrary to the zeroth-moment annihilation on all of \(\tau(F_6)\).

This is a necessary structure for eight-label, \(f_7=7\) survivors, not an exclusion of all of them.

## Replay

The replay verifies the relevant dimension identities and the exact literal-row census, independently checking moment kernels on distinct rational sample labels. The rank and causal projection proof above holds on arbitrary actual real labels and ranks; it is not a finite sample proof or native Lean stage theorem.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
