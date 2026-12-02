# A literal attached seventh at the old auxiliary cofactor pole

The $E=ZV+A\tau^2d^2=0$ case retained by the [undivided seventh-scale reduction](../dirk14-diffuse-d2-direct-signed-degree-five-quadratic-seventh-scale/README.md) is physically nonempty. On the interior degree-five pair there is an exact real signed scalar rule and seven actual reverse rows with $E=0$, a live genuine quadratic cofactor and a live original seventh marked square. This attaches the seventh, not any eighth or completed method.

Keep the original algebraic first six. Set the seventh normalized clock to $\tau=5/2$. Use the indicated simple root of the exact quadratic $E(d)$ with actual seventh self $d\in(1.5510,1.5512)$. The original reduced determinant lies in $(-5650,-5649)$; the zero belongs to the old auxiliary denominator, not to the actual Cramer solve. In particular $s=-1/\tau$, while the actual quadratic coefficient $q\in(-.25149,-.25147)$ and $\lambda(\tau)=q\tau^2\ne0$. The live true seventh height is in $(-.52392,-.52391)$. All three original marks follow from the same undivided mixed identity and the live remaining primitive coefficient. The other six taps use their chronological scalar solve.

At the true interior old pair, use the exact scale quartic from the paid six proper nodes. Its actual root is isolated in $(.05962,.05965)$, and the four uncommitted proper labels are isolated near $.21597,.40177,.79780,.93647$. The positive-scale scalar hull and all fourteen signed weights reconstruct using the original ordinary Lagrange rule. All sites lie in $[0,1]$ with physical gaps $>.0037$ and every $|w_i|>.00088$. The fourteen scalar and eleven actual cofactor identities hold. The strict degree-fourteen scalar discrepancy is in $(5.666,5.668)10^{-9}$.

The replay computes the seven actual chronological rows with their signed weights and independently checks all **49 scalar and 21 marked comparisons**. The actual old profiles and all ten eligible restore denominators are tested at the same physical clock set, with old dirty root in $(1.4851,1.4855)$. The final forward restoration and the four later chronological rows and anchor remain separate. There is no ordinary-order or stage bound here.

Use Python FLINT 0.9.0 and SymPy:

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
