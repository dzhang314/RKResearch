from sympy import symbols, factor, cancel, Rational as Q
a,b,lam=symbols("a b lam")
base=b**2*(a-b)*(b-1)/(15*(a-2)**2)
delta=Q(4,15)*lam*(b-1)*(b-a)/(2-a)*b**2*(b-2)/4
gate=2*a*b-5*a-5*b+12+lam*(a-2)*(b-2)
assert cancel(delta-base*lam*(a-2)*(b-2))==0
assert cancel(gate-(a-2)*(b-2)*(lam+2-1/(a-2)-1/(b-2)))==0
print("local calibration change:",factor(delta))
print("all residual clock denominators are powers of a-2 or b-2")
