# A five-site signed-square obstruction without denominators

Let an order-eight tableau over a characteristic-zero field be given, with a height cover through seven for the graph of $N=A-\gamma I$. Assume each of heights zero through four has a single active stage; active means an ancestor of a nonzero output. Write $c_i$ for those five stages' clocks in height order, not row order. The native theorem **Graded.FivePrefix.physical_square** gives a polynomial obstruction in just the five clocks and $\gamma$. This applies to every valid such cover, not just to true forward heights. It does not exclude a layout or diagonal by itself.

Set $r=8!b^T N^3$, supported on these first five rows, and let $d=2Ac-c^2$. The goal is to use the paid identity $\sum r_i d_i^2=0$ without recovering the last three defects or any individual $r_i$. Order eight supplies the five moments $M_k=\sum r_i c_i^k$ through degree four, and the three moments $\sum r_i d_i c_i^k=0$ through degree two. Each $M_k$ is given by a cubic with integer coefficients in $\gamma$. Filtration gives $c_0=\gamma$, $d_0=\gamma^2$, and $d_1=2(\gamma c_1+(c_1-\gamma)\gamma)-c_1^2$.

For $E_i(X)=\prod_{j\ne i}(X-c_j)$, let $e_i=E_i(c_i)$ and $V_i=M(E_i)=r_i e_i$. Apply the same cardinal polynomial to the three signed zero moments. Its leading two coefficients are $1$ and $c_i-\sum c_j$, so $V_i d_i$ is affine in $c_i$, with the same two coefficients for all five sites. Hence
$$I_i=(c_1-c_i)V_0d_0+(c_i-c_0)V_1d_1=(c_1-c_0)V_i d_i.$$
The obstruction uses only the two known defects:
$$\sum_i I_i^2\prod_{j\ne i}(e_jV_j)=(c_1-c_0)^2\prod_j(e_jV_j)\sum_i r_i d_i^2=0.$$
No mass, clock difference, or tap is divided out. The cardinal argument itself is a theorem over arbitrary commutative rings. Independent finite-field tests include repeated clocks and zero individual masses, and are not used as transfer evidence.

From this directory in the public repository:

    sha256sum -c SOURCE-SHA256SUMS
    sha256sum -c SHA256SUMS
    python3 -B direct.py | diff -u direct-exact.txt -
    python3 -B replay.py plan | diff -u closure.txt -
    python3 -B replay.py run --lean "$LEAN" --mathlib-path "$MATHLIB_ONLY" --build "$EMPTY" | diff -u native-exact.txt -

The pinned public `GradedProducts.lean` ancestor has one existing deprecation warning at line 21. Its source and complete warning bytes are allowlisted by exact hash for this module alone; every new module must compile without warnings. No prior project object is used by the cold runner.
