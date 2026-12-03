import sympy as S
T,Y=S.symbols("T Y")
Q=lambda F,x:S.Poly(F,T).integrate().eval(x)
P=T*(T-1)*(T-Y)
a,b=Q(P,1),Q(T*P,1)
c,d=Q(P,Y),Q(T*P,Y)
assert S.expand(a-(2*Y-1)/12)==0
assert S.expand(b-(5*Y-3)/60)==0
assert S.expand(c-Y**3*(2-Y)/12)==0
assert S.expand(d-Y**4*(5-3*Y)/60)==0
assert S.factor(a*d-b*c)==-Y**3*(Y-1)**3/120
print("Two original scalar primitive columns force the exact separated-sixth determinant.")
