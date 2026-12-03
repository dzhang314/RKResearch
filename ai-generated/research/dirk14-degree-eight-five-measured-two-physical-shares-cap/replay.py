import sympy as S
from itertools import permutations

T,s,t,y,z,w,ms,mt=S.symbols("T s t y z w ms mt")
J=lambda f,t:S.integrate(f,(T,0,t))
p=(T-y)*(T-z)
assert S.factor(J(p,z)*J(T*p,y)-J(T*p,z)*J(p,y))==-y*y*z*z*(y-z)**3/24
assert S.expand(S.Matrix([[x**j for x in (s,t,y)]for j in (1,2,3)]).det()-s*t*y*(t-s)*(y-s)*(y-t))==0
d=lambda j:ms*s**j+mt*t**j-w*t**(j+1)/S.Integer(j+1)
assert S.factor(d(2)-t*d(1)-w*t**3/6)==ms*s*(s-t)
assert S.factor((d(2)-t*d(1)).subs(s,t))==w*t**3/6
L=S.Matrix(7,7,lambda i,j:S.Symbol(f"M{i}{j}") if i>=j else S.S.Zero)
u,v=S.symbols("u v")
n=0
for A,B,i,j,O in permutations(range(7),5):
    if not (A<B and i<j and O<j):
        continue
    H=S.zeros(7,1)
    H[A]=u
    H[B]=v
    earlier=[a for a in (A,B)if a<i]
    assert S.expand((L*H)[i]-sum((L[i,a]*H[a]for a in earlier),start=S.S.Zero))==0
    n+=1
assert n==420
print("True defects, primitive determinant and 420 literal earlier-input masks replay exactly.")
