"""Exact elementary matrix facts used in the dirty old-value dispatch."""
from sympy import Matrix, cancel, solve, symbols
u,z,a,b=symbols('u z a b')
d=Matrix([[-u*u/2,-u**3/2],[z,z]])
assert cancel(d.det()-u*u*z*(u-1)/2)==0
g=Matrix([[a,u*a],[b,b]])
assert cancel(g.det()-a*b*(1-u))==0
r,c,v1,v2,v3=symbols('r c v1 v2 v3')
ans=solve([v1-r*c,v2-r*v1,v3-r*v2],[v1,v2,v3])
assert [ans[v]for v in (v1,v2,v3)]==[c*r,c*r*r,c*r**3]
print('two dirty old markers are independent when D=0; any early persistent pure line is one coordinate')
print('genuine clock-prefix recurrence gives the scaled actual evaluation on P3')
