# Real DIRK14 disjoint local constant fourth: no genuine ordinary head

**Scope.** Keep the real ordinary width-19 order-14 \(C(2)\),
literal-terminal-one full-\(E_{11}\) \(M_5\) entry with
\((k,z_{\rm core})=(2,1)\), nonzero numerical \(q\)-pools,
\(h=\mu H\) local and nonzero, \(Hw=0\), and \(f_5=3\).
Use the actual \(L=1\) normalization \(v=w\) of the
[short-fourth packet](../dirk14-m5-disjoint-local-short-fourth/README.md).
This excludes \(bw\notin U_r\) outright, including the hypothetical
thirteen-head quintic geometry of the
[identity reduction](../dirk14-m5-disjoint-identity-quintic/README.md).
It does not exclude an invariant ordinary head \(bw\in U_r\),
or change any unrestricted stage bound.

## 1. The actual grade \(6+7=13\) payment

The true forward bands are
\[
 F_6=\mathbb RH+w\mathcal P_3(c),\qquad
 F_7=\mathbb RH+w\mathcal P_4(c).
\]
Thus \(w c^3\) and \(w c^4\) are **actual pure vectors**
at grades six and seven. Their ordinary product read is paid
at order fourteen:
\[
                           b(w^2 c^7)=0.                           \tag{1}
\]
No individual sign is used in (1).

Suppose the actual ordinary covector \(bw\) has its
nonzero mismatch component
\[
                   bw=u+\lambda q,\quad u\in U_r,\quad\lambda\ne0.
\]
This is the already paid form when \(L=1\); it is not a
new affine assumption. Write products against stage
vectors in the ordinary Euclidean pairing. The vector \(w c^7\)
is in the **numerical** \(B_\infty=\operatorname{Ann}U_r\),
since that space is invariant under clocks and contains \(w\).
Hence \(u(w c^7)=0\). Equation (1) gives
\[
                            q(w c^7)=0.                            \tag{2}
\]
This step does **not** assign true grade seven to \(w c^7\).
Its ordinary read is paid by the two separate true pure
factors in (1); its \(U_r\) read is paid by numerical
clock invariance alone. The common true bands already gave
\(q(w c^j)=0\) for \(0\le j\le6\), using
\(q\mathcal P_3\subset M_7^0\) and \(w\mathcal P_3\subset F_6\).
Equation (2) is the additional seventh moment.

In particular, for the exact thirteen-head quintic geometry of
the identity reduction, the actual class residue
\(b_{\rm head}(\xi)=\lambda\eta/[P(\xi)K'(\xi)]\)
turns (1) into
\[
  0=\lambda\eta\sum_{\xi:K(\xi)=0}
             \frac{P(\xi)\xi^7}{K'(\xi)}
    =\lambda\eta\,\operatorname{lc}(P)\ne0.
\]
Here \(K\) is monic of degree 13, and \(P x^7\) has degree 12.
The equality is the leading coefficient in Lagrange
interpolation on 13 distinct real head clocks.
Clean and mask rows contribute zero since \(w=0\) there.
This calculation uses the real residue magnitudes, not just
the signs of the ordinary class signature.

## 2. A direct degree-uniform contradiction

Here is a proof without even the exact thirteen-head residues
or any finite root computation. The genuine scalar square and
terminal equation give \(w=P(c)\ne0\) on each actual head and
\(\Delta=G+SP=0\) there, with \(\deg P\le5,\ \deg S\le4\).
Since \(w,H\) have distinct literal nonzero directions and are
disjoint (\(H=1\) on its mask), at each clock the numerical trace
\(\operatorname{span}(1,H,w)\) is exactly the class trace on the
mask, the single nonzero head amplitude, and the literal clean
rows, omitting absent classes. It separates a clean and a head
even at the same clock. Numerical clock invariance and the
direct trace therefore make \(B_\infty\) the full class space,
of dimension 17.

Evaluate \(bw=u+\lambda q\) on each class indicator (in
\(B_\infty\)). All \(q\)-class sums on nonhead classes vanish.
The actual signed numerical \(q\) moments through nine vanish,
and its numerical pools are not all zero. Thus its supported
head labels number at least eleven, by distinct-node
interpolation. As \(\deg\Delta\le9\), this gives the polynomial
identity \(G+SP=0\). So \(P\mid G=xD\), \(3\le r=\deg P\le5\),
and \(P(1)\ne0\).

Let \(m_j=\sum_i q_i c_i^j\) be the actual signed scalar moments.
Since \(q\) is class-silent off the heads and \(w=P(c)\) on every
head, each signed moment in §1 has the polynomial expansion
\[
            0=q(w c^j)=\sum_{k=0}^r [x^k]P\, m_{k+j}
                                        \quad(0\le j\le7).
\]
Starting with \(m_0=\cdots=m_9=0\), successively take
\(j=10-r,\ldots,7\); the nonzero leading coefficient forces
every \(m_j\) through index \(r+7\) to vanish. In particular
there must be at least \(r+9\) distinct numerical head labels
with nonzero \(q\)-pools. This count stays valid when a clean
class uses the same numerical label as a head.

On the other hand \(P(c)-w-P(\tau)H\) is the true grade-at-most
\(\max(4,r)\) clean-only contrast of scalar model \(P\).
The only possible support clocks are the \(7-r\) omitted roots
of \(G\) and the literal terminal; the latter is a support
clock since \(P(1)\ne0\). **All \(8-r\) must be present**.
To prove this, if at most \(7-r\) support clocks occur, multiply
the actual contrast by their monic support hull \(S_0(C)\).
The stage vector is literally zero; its scalar model
\(f=P S_0\ne0\) has degree at most seven and vanishes at both
endpoints. At 1 the hull vanishes; at 0 either \(P(0)=0\) or
the literal clean origin belongs to the support and the hull
vanishes there. The actual grade is at most
\(\max(4,r)+7-r\). Pair with the scalar polynomial
\(f/[x(1-x)]\), of degree at most five. The total grade is at
most thirteen for each \(r=3,4,5\), but the demanded integral
is the strictly positive weighted square
\[
                \int_0^1 x(1-x)\bigl(f/[x(1-x)]\bigr)^2\,dx .
\]
This contradiction proves all the support classes exist without
a finite decision on which proper clock comes first.

Counting distinct actual trace directions gives at least
\[
          (r+9)\text{ head}+(8-r)\text{ clean}+1\text{ mask}=18 .
\]
The numerical class-space dimension is only 17. This excludes
the genuine ordinary head for the entire constant-factor cell.
In the same short-fourth chart the nonconstant affine factor
already gave \(bw\in U_r\) by the low-degree multiplier check,
so the remaining disjoint residuals all have eight head clocks.

## Replay

~~~sh
lean -j1 OrdinaryHead.lean
sha256sum -c SHA256SUMS
~~~

The new exclusion has no finite algebraic branch test. The
portable module checks the cleared ordinary-to-signed read,
the triangular moment cancellation, and the integer dimension
contradiction. The genuine grade \(6+7\), positivity of the
weighted scalar integral, and the numerical class trace argument
are mathematical. Prior exact quintic chronologies remain
independent packets; they are not hypotheses of §2.
