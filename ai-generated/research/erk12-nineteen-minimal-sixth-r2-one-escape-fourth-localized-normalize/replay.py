"""Three-phase exact Lagrange normalization."""
import sympy as s
a,b,c=s.symbols("a b c")
D=(a-b)*(a-c)*(b-c)
weights=[b*c*(b-c), -a*c*(a-c), a*b*(a-b)]
assert s.expand(sum(weights)-D)==0
assert all(s.expand(sum(v*z**j for v,z in zip(weights,(a,b,c))))==0
           for j in (1,2))
print("three same-clock phase identities verified")
