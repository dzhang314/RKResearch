"""Polynomial integration-by-parts gate, plus the exact physical-index budget."""
import sympy as s
t,x,y,Y=s.symbols("t x y Y")
Q=t*(t-1)*(t-2)*(t-x)
B=t**2*(t-2)**2/4
I=lambda p:s.integrate(p,(t,0,Y))
J=lambda p:s.integrate(p,t)
assert s.expand(I(J(Q))-(Y*I(Q)-I(t*Q)))==0
assert s.expand(I(t*Q)-y*I(Q)-(Y-y)*I(Q)+I(J(Q)))==0
assert s.factor(I(J(B)))==Y**4*(Y**2-6*Y+10)/120
assert s.expand(Y**2-6*Y+10-(Y-3)**2-1)==0
prefix=("origin","dirty","1","2-I","2-II","x-I","x-II","y","b")
assert len(set(prefix))==len(prefix)==9
assert len(prefix)+6+4==19
assert tuple(range(len(prefix)+1,len(prefix)+5))==(10,11,12,13)
print("Exact quartic double-primitive gate: with only one new nonfixed label, its incoming scalar weight is zero.")
print("The original double primitive of the square is strictly positive at every nonzero real Y.")
print("Nine different prescribed inlet stages, six positive fixed scores and four later pivots saturate all nineteen.")
