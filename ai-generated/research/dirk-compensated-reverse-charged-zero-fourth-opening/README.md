# Actual compensated inverse zero between the third and fourth nonzero weighted debuts

**Exact scope.** Use the true triangular compensated bank
\(T,\beta,x,\mathcal R\) of the
[weighted third theorem](../dirk-compensated-reverse-weighted-third-zero-diagonal/README.md),
with its actual degree-three/four primitive caps and
\(T\mathcal R\in\mathcal RP_1\). Let \(a,b,z\) be the
first three distinct nonzero weighted debuts; suppose the
first actual charged numeric-zero raw occurs strictly before
the fourth such debut. Then it lies after a charged third,
\[
     3(b/a)^2-7(b/a)+3=0,\qquad z/a=3(1+b/a)/5,
\]
and that **literal** charged zero has diagonal \(-z\).
This does not assert that this branch is realizable.
There is no ordinary support assumption on \(\mathcal R\),
no same-clock shear, and no special formal Lobatto data.

## 1. The independent intercept and exclusion after a neutral third

Set \(p=x(x-a)(x-b)\), \(\phi=Ip\), with \(I\) anchored
at zero. By the degree-three primitive fit through the two
first actual charged debuts,
\(\mathcal R/\beta=\kappa\phi\) there for a fixed nonzero
\(\kappa\), and \(\phi(a),\phi(b)\ne0\). Hence the identical
primitive fit excludes any charged zero before the third:
its physical prefix has \(\beta p=0\) and \(\phi(0)=0\).
The actual third diagonal is zero by the generic theorem.
When charged it has this same normalized ratio and
\(\phi(z)\ne0\). Its already paid degree-four fit gives
\[
              z(a^2+b^2-4ab)+ab(a+b)=0
\]
by the actual charge ratios at the three rows and the
affine interpolation of \(I(xp)/\phi\), as in the
[explicit first-three derivation](../dirk-compensated-reverse-weighted-fourth-cardinal-exclusion/README.md)
§1. The affine function \(\ell\) there is determined
by its **first two** values regardless of the third charge,
and
\(\ell(0)=ab(a+b)/[5(2b-a)(2a-b)]\).

Put \(p_4=(x-z)p\). Its weighted input is zero through
the alleged first charged zero, even with intervening
same-clock or ordinary-zero raws. Its actual affine
primitive error is determined at \(a,b\): it is
\((z-\ell)\mathcal R/\kappa\), because
\(I p_4=(\ell-z)\phi\) at those two rows.
At the actual numeric-zero row the scalar primitive
is zero, so \(\ell(0)=z\). If the third were neutral,
the generic theorem gives \(a+b=6z/5,ab=3z^2/10\).
Then \((2b-a)(2a-b)=9ab-2(a+b)^2=-9z^2/50\),
and \(\ell(0)=-2z/5\), impossible.
If charged, combine its genuine cubic relation with
the intercept. With \(r=b/a\), the equation gives
\(3r^2-7r+3=0\) after removing only nonzero \(a,b\),
\(a+b\), \((2b-a)(2a-b)\), and \(a^2+b^2-4ab\).
The last two are nonzero by the actual \(\phi\) values
and the stated charged third relation. Substitution gives
\(z/a=3(1+r)/5\).

## 2. Literal pure-zero diagonal after matching the entire actual prefix

Write \(\ell'=d\ell/dx\), nonzero since \(a\ne b\).
At each nonzero weighted label already seen \(t=a,b,z\)
we have \(I p_4(t)=(\ell(t)-z)\phi(t)=\ell' t\phi(t)\).
At **every** prior raw with such a clock, the identical
zero-input degree-four fit therefore gives
\(\mathcal R=\kappa\beta\phi\) literally; this also covers
zero ordinary weight there. At any prior nonzero
numeric label outside those three the ordinary weight
is zero by the debut condition, and the error coefficient
\(-\ell' x/\kappa\ne0\) forces zero charge too. At every
prior numeric-zero raw the charge is zero by the chosen
first charged zero, and \(\beta\phi=0\). Thus those two
actual input vectors agree on the entire strict prefix.
At the charged zero itself the input difference is
exactly \(\mathcal R_i\).

The true \(T\mathcal R\) and the degree-four \(T(\beta\phi)\)
fit express their difference as
\(\mathcal R L_1-\kappa\beta I\phi\) with \(L_1\) affine.
It is zero through the first two charged debuts by
causality and the true prefix agreement. Their ratios
force \(L_1=I\phi/\phi=x-\ell(x)\) at those two distinct
points, hence \(L_1=x-\ell(x)\) as affine functions,
by \(I\phi=x\phi-I(xp)\).
At the charged zero, where \(I\phi(0)=0\),
the genuine physical difference is also
\(T_{ii}\mathcal R_i\) by the strict prefix agreement.
Thus \(T_{ii}=L_1(0)=-z\). Nothing is asserted of a
later repeated zero after an independent new debut.

Both stdlib modes check the exact intercept algebra
and the primitive \(I\phi=x\phi-I(xp)\). No numerical
solution or Lean proof is used.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
