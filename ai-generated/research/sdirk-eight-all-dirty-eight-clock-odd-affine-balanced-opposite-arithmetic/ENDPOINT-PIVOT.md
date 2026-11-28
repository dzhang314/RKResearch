# Rank-safe alternative to the folded interpolation

Keep the opposite doubled-endpoint **linear \(M\)** assumptions and scaled invariants \(X=K A_2,\ J=BK^2\) from [the linear ingress](LINEAR-INGRESS.md). This is a reconstruction identity, not an additional exclusion of actual coefficient fibres. Write \(X=x_0+x_1t+x_2t^2\). The scaled trace is \(C+c_0x_0+c_2x_2=0\) where
\[
 \begin{split}
 C&=-\bigl[10-5m/3-(10-10m/9)h^2/m^2\bigr]/L,\\
 c_0&=(10-10m/9)\sigma/m^2-35(6-m)/(12m^4),\\
 c_2&=(10-5m/3)\sigma-35(6-5m/3)/(12m^2).
 \end{split}
\]
The two actual endpoint scaled defects \(z_-,z_+\) are nonzero. The paid U values give \(X(\pm h)=L/z_\pm-J z_\pm\). If \(E=(X(h)+X(-h))/2\), \(O=(X(h)-X(-h))/(2h)\), then \(x_0=E-h^2x_2,\ x_1=O\). The remaining trace pivot is \((c_2-h^2c_0)x_2\), so on its regular branch this recovers all of \(X\) affine in \(J\) before any rear or front S row is imposed.

The genuine loss of this pivot has the single irreducible degree-seven numerator
\[
 8h^7-48h^6-444h^5+1100h^4-150h^3-2052h^2-1263h-219,
\]
with actual denominator \(36Lm^4\). It is coprime to the numerators of \(C,c_0\); the exact replay verifies both. Thus in the actual loss branch \(E=-C/c_0\ne0\). As \(E=(z_-+z_+)(L/(z_-z_+)-J)/2\), the sum \(z_-+z_+\) is genuinely nonzero there and
\[
          J=L/(z_-z_+)-2E/(z_-+z_+).
\]
Then any one actual S read at \(s\) fixes \(x_2\) from \(X(s)=E+sO+x_2(s^2-h^2)\) and \(X(s)=L_4(s)/z_s-Jz_s\). The pivot \(s^2-h^2\ne0\) is exactly the true S versus D role guard. Consequently this alternative normalization has **no unresolved affine rank zero**, though the resulting graph and remaining S conditions still need to be checked in the actual degree-seven coefficient branch and in the regular phase. No \(\lambda=\pm1\) or canceled D mass assumption enters.

Run **python check_endpoint_pivot.py** with SymPy 1.14 for the exact rank-loss and affine identities.
