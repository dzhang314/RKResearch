#!/usr/bin/env python3
import sympy as S
j,t,z,k,Q=S.symbols("j t z k Q")
f=lambda j:((j+2)*k-1)*t-(j+3-Q)*k*z
assert S.expand(f(j+1)-f(j)-k*(t-z))==0
a,s,x=S.symbols("a s x")
J=S.factor(S.integrate(x*(x-s)*(x-a),(x,0,a)))
assert S.expand(12*J-a**3*(2*s-a))==0
grid=[0,a/2,a]
weights=[a/6,2*a/3,a/6]
assert all(S.expand(sum(w*x**i for w,x in zip(weights,grid))
                    -a**(i+1)/(i+1))==0 for i in range(4))
print("nested recurrence slope, literal donor doubling and Simpson moments passed")
