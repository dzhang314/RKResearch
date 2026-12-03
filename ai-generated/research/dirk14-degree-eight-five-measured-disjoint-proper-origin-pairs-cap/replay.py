import sympy as S

T,s,y,z=S.symbols("T s y z")
J=lambda f,t:S.integrate(f,(T,0,t))
assert S.expand(J((T-s)**2*(T-y),y)+y**2*((y-2*s)**2+2*s*s)/12)==0
assert S.expand(J(T*(T-s)*(T-y),y)-y**3*(2*s-y)/12)==0
assert S.expand(J(T*(T-s)*(T-y),s)-s**3*(2*y-s)/12)==0
assert S.expand(J(T*(T-s)*(T-y),s).subs(y,2*s))==s**4/4
assert J(T*(T-s),s)==-s**3/6
assert S.factor(S.Matrix([[s,y],[s**2,y**2]]).det())==s*y*(-s+y)
p=(T-y)*(T-z)
assert S.factor(J(p,z)*J(T*p,y)-J(T*p,z)*J(p,y))==-y*y*z*z*(y-z)**3/24

from itertools import permutations

# Only actual columns: test the return tap with arbitrary lower-triangular entries.
L=S.Matrix(7,7,lambda i,j:S.Symbol(f"L{i}{j}") if i>=j else S.S.Zero)
a,b=S.symbols("a b")
early=late=0
for s1,s2,O1,O2,i,j in permutations(range(7),6):
    if not (s1<s2 and O1<O2 and s1<i and O1<i<j):
        continue
    targets=(O1,O2,i) if O2<j else (i,j)
    early+=O2<j
    late+=j<O2
    for receiver in targets:
        # For a past donor return, the pooled primitive forces b=-a.
        ws2=-a if s2<receiver else b
        assert S.expand(L[receiver,s1]*a+L[receiver,s2]*ws2
                        -a*(L[receiver,s1]-L[receiver,s2]))==0
    if j<O2:
        assert L[i,O2]==L[j,O2]==0
assert early>0 and late>0
print(f"Proper/zero pairs: exact primitive determinants and {early+late} six-position column comparisons.")
