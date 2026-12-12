#!/usr/bin/env python3
import sympy as S

a,b,x,m=S.symbols("a b x m")
u,v=S.symbols("u v")
taps=S.solve([u+v-m,a*u+b*v-x*m],[u,v])
assert S.cancel(taps[u]-(x-b)*m/(a-b))==0
assert S.cancel(taps[v]-(a-x)*m/(a-b))==0
assert S.cancel((x*x*m-a*a*u-b*b*v).subs(taps)-(x-a)*(x-b)*m)==0
assert S.cancel(taps[v].subs(x,a))==0 and S.cancel(taps[u].subs(x,b))==0
print("two-source stage-twelve advance and grade-six commutator verified")
G,J,Q,N,W,z=S.symbols("G J Q N W z")
A=(G-z)*J-W*N;B=z*(z-G)-W*Q
assert S.expand(z*A+J*B+W*(z*N+J*Q))==0
print("raw-marker elimination verified without division by N or v")
