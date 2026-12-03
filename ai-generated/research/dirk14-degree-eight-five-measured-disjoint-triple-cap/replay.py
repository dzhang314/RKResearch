import sympy as S

T,s,y=S.symbols("T s y")
J=lambda f,t:S.integrate(f,(T,0,t))
assert S.expand(J((T-s)**2*(T-y),y)+y**2*((y-2*s)**2+2*s*s)/12)==0
assert S.expand(J(T*(T-s)*(T-y),y)-y**3*(2*s-y)/12)==0
assert J(T*(T-s),s)==-s**3/6

from itertools import combinations

# Arbitrary literal lower-triangular entries; only the support change is tested here.
L=S.Matrix(7,7,lambda i,j:S.Symbol(f"L{i}{j}") if i>=j else S.S.Zero)
a,b,c=S.symbols("a b c")
future=past=0
for copies in combinations(range(7),3):
    for O,y in combinations([j for j in range(7) if j not in copies],2):
        u=S.zeros(7,1)
        if copies[-1]>y:
            for j,t in zip(copies,(a,b,c)):
                u[j]=t
            delta=S.zeros(7,1)
            delta[copies[-1]]=-(a+b+c)
            assert S.expand(sum(u+delta))==0
            assert (L*delta)[O]==(L*delta)[y]==0
            future+=1
        else:
            for j,t in zip(copies,(a,b,-a-b)):
                u[j]=t
            assert S.expand(sum(u))==0
            past+=1
assert (future,past)==(126,84)
print("Triple: exact null primitives and all 210 physical compensation support placements.")
