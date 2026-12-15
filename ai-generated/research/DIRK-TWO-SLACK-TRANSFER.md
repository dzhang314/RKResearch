# One transfer argument for the two-slack DIRK banks

**Written and independently audited; not Lean-certified.** This is
the shared transfer step for the [supported allocations](DIRK-SUPPORTED-TWO-SLACK.md)
and the [first-deficient allocation](DIRK-ALL-FIRST-DEFICIENT.md),
including the [grade-eighteen entrance](DIRK-THIRD-GAIN-18.md).
It preserves the existing thresholds and the isolated-origin input.

Put \(g\ge2,\ m=2g^2+5g-1\), and use the physical basis
\(q_n=p_{n-1}\) for \(2\le n\le m+1\) over a field of
characteristic zero or greater than \(2m\). The anchored bank has
diagonal \(X\), lower triangular \(B\), and common \(g\)-dimensional
error space \(W\), with \(q_2\in\operatorname{im}X+W\) and
\[
 (X-nB)q_n\in W,\qquad q_{n+1}-Xq_n\in W .
\]
The shift stops at \(n=m\), but the final primitive is paid.
On a physical prefix use \(P_i\) with kernel \(W_i\), and put
\(T_i=P_iX_i,\ D_i=P_iB_i\). Both have full row rank. The
normalization prefix \(b\) sees all of \(W\) and the primitive
detects every error there. Thus from \(b\) on, \(P_i\) is injective
on the generic kernel of \(T_i-nD_i\) and on \(\ker D_i\).

## Common entrance

Use the final prefix \(\ell\) supplied by the corresponding block
geometry and omit its subscripts. Put \(H=\ker T\cap\ker D\),
\(h=\dim H\). The end primitive kernel vanishes through \(b\):
either it is supported on the last block or its restriction to the
first full block lies in that block's supported end kernel.
Thus \(XH=0\) by detection through \(b\).
We need the following predecessor test, also over extensions:
\[
 (T-cD)u=0,\ Tu=Pz,\ z\in H,\ c\ne0
 \quad\Longrightarrow\quad z=0,\ u\in H .                    \tag{A}
\]

Indeed if the end kernel is supported on the final block \(J\),
restrict to the end \(i\) of the earlier block \(I\) whenever its
end kernel is supported there. Then \(z|_i=0\). In the
first-deficient allocation instead take \(i=\ell\), the end of the
full \(J\). In the second-deficient allocation take the end of the
full \(I\). In these latter cases \(z|_i\) belongs to the zero
fiber of the supported kernel of that full block, and is in its
primitive image on that fiber. Thus in all cases there is a vector
\(v\) vanishing through \(b\) with \(D_i v=P_i z|_i\) (take zero
when \(z|_i=0\)). Now \(cu|_i-v\in\ker D_i\), so \(u|_b=0\).
Detection gives \(Xu=z\) exactly; since \(XH=0\) it follows that
\(z=0\). The second-deficient end kernel need not be clock invariant
for this test; its invariance is restored by the scalar reduction.

For \(h<g\) take \(t=g-h\) shifts. Restrict only the initial state
modulo \(H\) into a fixed complement. The constant shift rows
\(Pv_{a+1}=Tv_a\) are independent, \(t(\ell-g)\) in number.
A square determinant containing all of them uses \(\ell+tg-h\)
primitive rows \((T-(n+a)D)v_a=0\). It loses \(t\) degrees at zero
from the initial \(\ker T/H\), and \(t\) at infinity from the
clock-multiple chains of the invariant \(\ker D\). Before restoring
invariance in the second-deficient case use just the supported
codimension-one subspace of \(\ker D\), losing \(t-1\) there.
These losses are constant column changes. With
\(\ell=m-g^2+\epsilon\) and \(\eta=1\) for this second-deficient
entrance only (otherwise zero), the degree after the zero factors
is at most \(\ell+tg-h-2t+\eta\).

No three consecutive actual columns vanish through \(b\).
Both shifts and their corresponding primitive relations would
be exact globally, since the errors vanish through \(b\).
The latter two inputs then have the same first nonzero position
at a proper clock, demanding different primitive ratios.
For \(t\ge2\) this makes every actual projected tuple nonzero.
For \(t=1\), a zero projected pair at \(n\ge3\) has predecessor
in \(H\) by (A), again giving three such columns. Thus at least
\(m-t-\mathbf1_{t=1}\) sample tuples are nonzero. Their number
beats the degree above by
\[
                  g(h+1)-\epsilon-\eta-\mathbf1_{t=1}>0.
\]
Here \(\epsilon+\eta\le2\); for \(g=2\) crop the both-full end
\(\ell=15\) to \(\ell=14\) as in
[the block geometry](DIRK-THIRD-GAIN-18.md#1-the-compressed-bank-and-its-intervals),
so \(\epsilon+\eta\le1\). The square minors vanish identically.

The decreasing start flag in \(K(n)=\ker(T-nD)\) contains \(H\)
and still has a nonzero moving direction after \(t=g-h\)
steps, hence stabilizes before then. At the stable flag, \(P\)
determines each successor, and (A) shows that no successor
lands nontrivially in \(H\). As in
[the transfer construction](DIRK-HIGHER-GAIN.md#an-invertible-rational-transfer),
the shifted-back image of the transition is a moving complement
of \(H\), giving a rational basis \(R\) and invertible \(G\) with
\[
          (T-nD)R=0,\qquad P R(n+1)G(n)=T R(n).
\]
The initial-state projection of the generic \(t\)-chain identifies
its kernel with this moving complement modulo \(H\). In particular
after rank-one reduction the chain has nullity one.

The only \(h=g\) endpoint in the block geometry is \(g=2\) and
a final \((2,0)\) block with two zero clocks. Property (A) still
holds. On a complement of \(H\), \(T-nD\) is square with nonzero
determinant of degree at most \(\ell-2\le11\), since
\(\ker T=\ker D=H\). At least six of the seventeen physical columns
restrict into \(H\). Each such column except the first forces its
predecessor into \(H\) by (A). This contradicts the three-column rule.

## The shared scalar obstruction

After the allocation-specific rank reduction, write the rank-one
basis as a primitive polynomial column \(r(n)\) of degree \(d\),
with \(0\ne r_{\le b}\) of degree at most \(d-2\). Primitivity means
coordinate gcd one. We now use the fully clock-invariant
\(\ker D\), and assume the reduced numerator of \(G\ne0\) divides
\(n\). The last section proves this numerator input for both exits.

## Final coordinates alone pay the cost

Let \(\nu\) count starts \(2\le n\le m-t+1\) where the projected chain has nullity greater than
one. The chain equations are \((T-(n+j)D)v_j=0\), \(Pv_{j+1}=Tv_j\). Keep all \(t(\ell-g)\)
independent constant shift rows and complete to a maximal independent row selection over the
rational function field. For a one-dimensional generic chain the vector of signed cofactors
uses
\[
                   L=\ell+tg-h-1
\]
primitive rows. Its last state is \(\lambda(n)r(n+t)\) with nonzero polynomial \(\lambda\), by
primitivity. Every exceptional parameter gives a common linear factor.

Deleting a **last-state** coordinate preserves all \(t\) independent initial kernel vectors at
zero (initial \(\ker T\) modulo \(H\), all successors zero). Thus \(n^t\) divides every
last-state cofactor. At infinity, after dividing primitive rows by \(n\), at least \(t-1\)
independent vectors \((u,Xu,\ldots,X^t u)\) survive deletion: use \(u\in\ker D\) in the initial
complement and impose the one deleted coordinate equal to zero. This loses \(t-1\) degrees.
Both assertions follow by a constant column change on each square minor. Consequently
\[
     d+\nu\le L-(t-1)-t=m-2g-h(g-1).                        \tag{1}
\]
In particular \(2\le d<m\). In fact \(G\) has a finite nonzero limit. Write \(r=\sum r_i n^i\)
here with coefficient vectors \(r_i\). Then \(r_d\in\ker D\), so \(Pr_d\ne0\) by detection. If
\(j<d\) were maximal with \(Tr_j\ne0\), the pencil would give \(Dr_j=Tr_{j+1}=0\) and
\(r_d\in H\). The leading transfer would give \(Tr_j=\tau Pr_d\) with \(\tau\ne0\). Clock
invariance and injectivity of \(P\) on \(\ker D\) would force \(Xr_j=\tau r_d\), impossible as
\(Xr_d=0\). Comparing the top two terms on a degree-\(d\) row in \(G r(n+1)-Xr(n)\in W_\ell\)
gives
\[
            G=\tau(1-d/n+O(n^{-2})),\qquad \tau\ne0 .
\]
The error is read through \(b\) and has growth at most \(d-2\). The numerator condition now
forces
\[
                        G=\tau n/(n+d).                      \tag{2}
\]
For \(t\ge2\) the **penultimate** cofactor state is unprojected too, hence
\(\lambda'(n) r(n+t-1)\) for some polynomial \(\lambda'\). Therefore
\(\lambda=G(n+t-1)\lambda'\) has the extra zero \(1-t\), distinct from zero and every sample.
Subtract one more in (1) if \(t\ge2\). In all cases
\[
                        d+\nu\le m-5.                        \tag{3}
\]
Indeed \(2g+1\ge5\) when \(t\ge2\), and \(2g+h(g-1)=g^2+1\ge5\) when \(t=1\). The extra zero
matters only at \(g=2,h=0\); for \(g\ge3\) even the weaker endpoint losses \(t-1,t-1\) suffice.

## Keep suffixes, not projected edges

All paid ratios (2) are units. At a nonexceptional start the actual projected tuple is a scalar
multiple of the polynomial transfer with those ratios, since the predicted final vector is
nonzero. For \(t\ge2\) this scalar cannot be zero by the three-column observation. Retain just
the last \(t-1\) edges of every such tuple. Both states there are unprojected, and the
predecessor of each edge agrees at least through \(b\) because \(H\) vanishes there. The number
of distinct edges is at least
\[
                  (m-t-\nu)+(t-2)=m-\nu-2 .
\]
There is a good start by (1) and \(t\le g\); each distinct additional start adds at least one
edge.

For \(t=1\) keep every nonexceptional start \(n\ge3\). If the tuple has scalar \(a\), the
discrepancy \(z=q_n|_\ell-a r(n)\) lies in \(H\). Apply (A) at \(c=n-1\) to
\(u=q_{n-1}|_\ell-a r(n-1)/G(n-1)\). It gives \(z=0\) and \(u|_b=0\). The scalar cannot vanish,
again by the three-column observation applied to \(q_{n-1},q_n,q_{n+1}\). This gives the same
count without any proper-tail assumption.

Thus on at least \(d+3\) distinct retained edges, \(q_n|_\ell=a_n r(n)\), \(a_n\ne0\),
\(a_{n+1}=G(n)a_n\), with the analogous successor value and the predecessor value
\(a_n r(n-1)/G(n-1)\) through \(b\). Scalars on shared vertices agree by primitivity. The
largest paid sample is \(m+1\), and every ratio used has argument between 2 and \(m\); (1) pays
all denominator shifts in the stated characteristic.

## One row identity, exact or sampled

For a new physical row \(i\), choose a fixed row \(E\) lifting its error from a detecting
prefix \(F<i\). Write \(x=X_{ii},\ a=B_{ii}\), and for already polynomial rows put
\[
 u=E r_F,\quad e=xu-E X_F r_F,\qquad
 Q=\sum_{j<i}B_{ij}r_j+a u-E B_F r_F,\quad \rho=x-na .
\]
Subtract \(u\) from the normalized new entry, writing the adjusted value as \(z\). For the
multiplier \(\tau n/(n+\delta)\) the primitive and clock equations give
\[
 \rho z=N:=nQ-e,\qquad
 \tau n z_+=(n+\delta)(xz+e),\qquad
 \tau z_+=(n+\delta)(az+Q),                                  \tag{4}
\]
where \(+\) means shift by one. The last identity cancels only \(n\). For \(\rho\not\equiv0\)
the two primitive readings and the last identity give, without division at either endpoint,
\[
       \tau N_+\rho=(n+\delta)(xQ-ae)\rho_+.                  \tag{5}
\]
If (5) is an identity, then \(\rho\mid N\) since \(\rho,\rho_+\) are coprime. Thus \(z=N/\rho\)
is polynomial and obeys (4). When \(x=a=0\), the corresponding identities are
\(N=0,\ z(n)=(n-1+\delta)Q(n-1)/\tau\).

**Sampled use.** Continue from \(\ell\) to the whole bank with \(F=b,\ \delta=d\), starting
with actual values \(q_{n,i}/a_n-u(n)\) at every retained vertex. Assuming previous degrees at
most \(d\), we have \(\deg Q\le d,\ \deg e\le d-2\). Equation (5) has degree at most \(d+2\),
so the \(d+3\) edges make it an identity. The polynomial \(z\) has degree at most \(d+1\);
degree \(d+1\) would force \(x=\tau\) and \(\delta=d+1\) by the two highest coefficients of the
middle equation in (4), impossible. Both actual values are forced: adjacent nonidentical linear
factors cannot vanish together; if \(x\ne0\) the clock propagates agreement in either
direction, and if \(x=0,\ a\ne0\) both factors are units. If \(x=a=0\), \(N\) of degree at most
\(d+1\) vanishes identically, so \(Q=e/n\). The displayed polynomial for \(z\) gives the second
vertex by the clock and the first by the preceding clock step, using only its known predecessor
through \(b\) because \(x=0\). In every case \(r_i=z+u\) has degree at most \(d\).

The retained edges now place at least \(d+4\) independent columns in a common coefficient span
of dimension at most \(d+1\), a contradiction.

**Exact use.** If the existing rows of a matrix transfer are \(r_j f\) for a nonzero rational
row \(f\) with \(f_+G=\tau n f/(n+\delta)\), apply the same identities without a degree cap or
samples. For \(\rho\not\equiv0\), the primitive equation first forces \(R_i-u f=(N/\rho)f\),
and (5) proves polynomiality. For \(x=a=0\) the clock and primitive give \((R_i-u f)_+G=nQ f\);
invertibility of \(G\) gives the same polynomial multiple of \(f\) as above. Therefore a
polynomial prefix of this form seeing all errors continues in that form throughout any existing
rational transfer.
## Discharging the numerator hypothesis

**Supported exit.** Retain the [geometric reductions](DIRK-SUPPORTED-TWO-SLACK.md) through the
scalar two-short and second-deficient cases. In particular the earlier block \(I\) has
supported end kernel; on the final block \(J\) the zero fiber is even and its primitive image
and kernel both equal \(H\). Let \(Z\) be the entire zero-clock coordinate space supported on
\(J\). Then \(H\subseteq Z,\ B_\ell Z=H\). Property (A) holds even with the target \(z\in Z\):
restrict to the end of \(I\) to get zero clock and primitive reads there, hence \(u|_b=0\) by
support. Thus \(Xu=z\) exactly, which forces \(z=0\) by disjoint clock supports. This works
over any field extension.

Write \(G=\beta/\alpha\) in lowest terms, \(q=\beta/\gcd(\beta,n)\). From
\(\alpha Tr=\beta Pr_+\) we have \(q\mid Tr,Dr\). Project \(r\) into a complement of \(H\) and
divide by \(q\): the result \(s\) is polynomial since \((T,D)\) is injective on the complement.
Then
\[
 (T-nD)s=0,\qquad \alpha Ts=\gcd(\beta,n)\,Pr_+ .
\]
Consequently \(r(a)\notin Z\) whenever \(a\ne1\): evaluate at \(a-1\) and apply the stronger
(A), using primitivity. This includes \(a=0\).

If \(q\) were nonconstant, any root \(a\) over a splitting field would give \(r(a)\in H\), so
\(a=1\). Then \(r(1)\in H\) and \(Pr(1)\ne0\). Evaluating the original transfer at zero gives
\(\beta(0)=0\), hence \(\alpha(0)\ne0\). Divide \(\alpha nDr=\beta Pr_+\) by \(n\) and evaluate
at zero to get \(Dr(0)\in PH\); also \(Tr(0)=0\). Since \(B_\ell Z=H\) and \(XZ=0\),
subtracting a suitable vector of \(Z\) leaves \(r(0)\) in \(H\), a contradiction. This proves
\(\beta\mid n\) without a second quotient bank or a valuation lemma.

**First-deficient exit.** Use the
[preceding-plateau reduction](DIRK-ALL-FIRST-DEFICIENT.md#the-earlier-error-line).
It supplies a prefix \(F\le b\) detecting \(W\), with
\(R_F=w_F s\), \(w\in W\), \(s\ne0\), and \(X_F w_F,B_F w_F\in W_F\).
Let \(x_*,b_*\in W\) lift \(X_F w_F,B_F w_F\), respectively, and
write \(\delta=Xw-x_*,\ \gamma=Bw-b_*,\ Z=R-ws\).
Reading the two errors on \(F\) gives
\(Z_+G=XZ+\delta s=nBZ+n\gamma s\).
The first nonzero row \(z\) of \(Z\) occurs by \(b\), since
\(P_b\) is injective on the generic kernel through \(b\).
Its equations, with clock \(y\), primitive diagonal \(c\) and
row corrections \(\alpha=\gamma_i,\beta=\delta_i\), give
\[
 (y-nc)z=(n\alpha-\beta)s,\qquad z_+G=yz+\beta s,\qquad
 K=y\alpha-c\beta\ne0 .
\]
Indeed if \(y=c=0\) the first identity forces \(\alpha=\beta=0\); otherwise \(K=0\) makes
\(z_+G=0\). Write \(s=(y-nc)f,\ z=(n\alpha-\beta)f\). Then \(f_+G=nKf/((n+1)\alpha-\beta)\),
and \(\alpha\ne0\) by regularity of \(G\) at infinity. Apply the exact row identity with this
linear multiplier starting at \(F\). All rows of \(R\) are polynomial multiples of \(f\); the
polynomials are primitive since the two displayed affine factors are independent and obtained
by row combinations through \(b\). Thus the transfer has rank one, the primitive multiplier has
numerator dividing \(n\), and the terminal block's two-degree growth gives precisely the degree
gap required above. There is no need to deduce \(d=3\).
