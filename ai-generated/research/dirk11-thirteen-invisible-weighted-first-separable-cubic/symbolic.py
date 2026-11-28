import sympy as S
X,t,p,l,m=S.symbols("X t p l m")
D=10*(2*p+3)
B=l*X-m
C=((8*p+6)*X-2*p)*B-p*X*(X-1)
F=S.Poly(C*(B+X-1)-D*(X-1)*B*B,X)
g0=6*(p+1)
g1=5*p+6-(18*p+30)*l+(12*p+24)*m
g2=2*p*l-(7*p+6)*m-p
g3=p*m
G=S.Poly(g3*t**3+g2*t*t+g1*t+g0,t)
n=1-m*t;d=1-l*t
H=sum(F.nth(i)*n**i*d**(3-i) for i in range(4))
assert S.expand(H-(l-m)**2*G.as_expr())==0
assert S.expand(G.eval(-1)-D*(l-m))==0
assert S.expand(g3+l*g2+l*l*g1+l**3*g0-(l-m)*F.LC())==0
assert S.expand(F.discriminant()-(l-m)**2*G.discriminant())==0
print("Exact Möbius cubic, pole, and discriminant covariance all verified.")
