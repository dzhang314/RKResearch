# Real DIRK14: a charged inverse zero cannot follow the six regular affine h=2 debuts

**Exact scope.** Original real ordinary width-19 order-14
lower triangular Runge–Kutta tableau, full \(E_{11}\),
true \(M_6\) double gain \(E_7\to E_8\), actual
\((k,z)=(1,2)\), both numerical \(q,bw\) pools live,
genuine local two-carrier \(d\), \(f_5=4\), escaping fourth,
zero second signed terminal quotient, and genuinely affine
\(u=S/J\) with \(\deg J=2\).
In the actual compensated inverse chronology, a charged
numeric-zero raw cannot be the first event after six regular
nonzero distinct weighted debuts, before any genuine new
nonzero weighted label or neutral ordinary-live nonzero raw.
This treats the charged-zero seventh only; its ordinary
coefficient and its diagonal are not required to be zero.
Silent intervening raws and any regular old-label copies
preserving the actual measured ratios are allowed.

## 1. Retain the physical zero-row diagonal in the higher moment

Use the same actual retained triangle \(T\), inverse clock
\(x\), actual signed scalar \(\beta\) and high head \(\eta\)
as in the
[actual-sixth theorem](../dirk14-m6-one-two-live-bw-affine-h2-actual-sixth-diagonal-and-moments/README.md).
Its first six actual nonzero weighted values \(t_i\)
are charged regular, with \(v=t_6\ne0\). Put \(H_6=\prod_i(x-t_i)\),
\(\rho_i=\eta_i/\beta_i\) on these genuine weighted points,
and \(M_j=\sum_i t_i^j/[\rho_i H_6'(t_i)]\).
The same theorem pays the actual \(\kappa\ne0\) recurrence
\[
            (1/X-\kappa)M_X=-\kappa v M_{X-1},
                                \quad X=2,\ldots,7              \tag{1}
\]
and first live \(M_j,\ j\ge1\), of index at most four.
None of this assumes a later diagonal.

Suppose the alleged next raw is charged at \(x=0\).
Write its actual diagonal as \(\Delta\), arbitrary;
then \(\eta\ne0\) there. Choose \(Q\in P_3\) and
\(S\in P_5\) so \(t_i S(t_i)=\rho_i Q(t_i)\)
on the six measured nodes. The actual input
\(g=\beta xS-\eta Q\) vanishes through its entire
strict prefix, including all silent raws, old regular
copies and any uncharged inverse zeros (at those zeros
the anchor \(xS\) and the high head both vanish).
At the current charged zero, \(g=-\eta Q(0)\);
hence \(Tg=-\Delta\eta Q(0)\). The actual scalar and
head bands give \(Tg=\beta I(xS)-\eta V\), \(V\in P_4\).
Since \(I(xS)(0)=0\), the current zero row requires
\(V(0)=\Delta Q(0)\). No shear, division by its clock,
or assumption on its \(\beta\) was used.

On the six earlier measured sites \(V(t_i)=I(xS)(t_i)/\rho_i\),
whereas \(Q(t_i)=t_i S(t_i)/\rho_i\).
Lagrange evaluation of both polynomials at zero therefore says
\[
 \sum_i\frac{I(xS)(t_i)/t_i-\Delta S(t_i)}
                     {\rho_iH_6'(t_i)}=0
\]
for all those matched pairs. The functional of \(S\in P_5\)
has a unique representation on the six \(S(t_i)\).
After multiplication by \(\rho_i/t_i\), its representing
row annihilates \(P_3\), so is \((A+Bt_i)/H_6'(t_i)\)
for some scalars \(A,B\). Thus \(S=x^k\) pays the
independent actual pure-row relation
\[
     (1/(k+2)-A)M_{k+1}=\Delta M_k+B M_{k+2},
                                               \quad k=0,\ldots,5.   \tag{2}
\]
This uses the true \(\eta\) strips, not the affine
lower-charge multiplier at degree six.

## 2. Exact incompatibility of both recurrences

The calculation is the scalar part of the earlier
[one-core pure-seventh argument](../dirk14-m6-one-one-node-local-constant-one-clean-affine-reflected-pure-seventh-exclusion/README.md);
the different physical chronology was paid above.
Here are the explicit elimination and the final
two genuine diagonal values. For \(k=1,\ldots,5\)
put \(U=1/(k+2)\). Use (1) at \(X=k+1\)
to eliminate \(M_k\) using \(\kappa v\ne0\),
then multiply (2) by \(U-\kappa\) and use (1)
at \(X=k+2\). After multiplying by \(1-U\ne0\)
it gives \(C(U)M_{k+1}=0\) with
\[
 C(U)=(U-\kappa)\left[(1-U)(U-A)
        +\frac{\Delta}{\kappa v}\,[U-\kappa(1-U)]\right]
             +B\kappa v(1-U).
\]
This is a monic-up-to-sign cubic with leading coefficient
\(-1\). Thus at most three of \(M_2,\ldots,M_6\) can
be nonzero. Their zeros form a prefix by (1) since \(v\ne0\).
Together with the actual first-live bound this gives
first live exactly four, \(\kappa=1/4\).
Now \(M_1=M_2=M_3=0,\ M_4\ne0\); (2) at
\(k=2,3\) forces \(B=0,\ A=1/5\).
Equation (1) gives \(M_5=5vM_4,\ M_6=3vM_5\);
(2) at \(k=4,5\) gives respectively
\[
                   \Delta=-v/6,\qquad \Delta=-6v/35 ,
\]
differing by \(v/210\ne0\). This proves the stated
charged-zero seventh exclusion. It does not use a
zero-diagonal theorem at row seven.

## Replay

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

Exact standard-library polynomial coefficients and
rational interpolation verify the scalar identities
in both modes. Original tableau support and grade
payments are the written proof and pinned sources.
No new Lean or unrestricted stage result.

