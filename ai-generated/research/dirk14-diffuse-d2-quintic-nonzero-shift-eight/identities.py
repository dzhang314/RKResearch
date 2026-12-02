#!/usr/bin/env python3
import sympy as s
x,z,b4=s.symbols("x z b4")
L=[z,-z*(4*z-1)/(z+2),z*(4*z-1)*(z*z+11*z-3)/((z+2)*(4*z+5)),
      -z*(4*z-1)*(7*z**3+23*z*z-14*z+2)/((z+1)*(z+2)*(4*z+5)),b4]
A=(2*z+1)/(6*z)
h=[1,-1,*L];inv=[s.S.One]
for k in range(1,7):inv.append(s.factor(-sum(h[j]*inv[k-j]for j in range(1,k+1))))
for k in range(5):
    m=x**k-x**(k+1)-sum(L[j]*x**(k-1-j)for j in range(k))
    T=s.factor(sum(a*inv[p[0]+1]/(p[0]+2)for p,a in s.Poly(m,x).terms()))
    if k<4:assert s.factor(T-A*L[k])==0
    else:assert s.Poly(m,x).nth(5)==-1
print("All four universal Laurent top proportionalities and the exact P6 top coefficient pivot passed.")
