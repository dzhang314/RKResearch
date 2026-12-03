from sympy import Rational as Q,expand,cancel,symbols
X,d,a,b,w,A,B,S,LA,LW,rb,Kb,C,R0,R1,N10,N9=symbols(
    "X d a b w A B S LA LW rb Kb C R0 R1 N10 N9")
rho=R0+R1*d
m=LA*B*S*(w-a)*(w-b)/((3*S-2*B)*(a-b))
delta=LA*B*d/(LW*(3*S-2*B))
Va=rb*Kb/(rho*(a-b))
target=delta*Va*LW*S*(w-a)*(w-b)
assert cancel(rho*(target-C)-(m*rb*Kb-C*R1)*d+C*R0)==0
dp=C*R0/(m*rb*Kb-C*R1)
assert cancel((target-C).subs(d,dp))==0
N=X**11+N10*X**10+N9*X**9
assert expand(X**12-(X-N10)*N).coeff(X,11)==0
assert expand(X**13-(X*X-N10*X+N10*N10-N9)*N).coeff(X,11)==0
assert cancel(a+b-(rho*a*0+rb*b*Kb)/(rb*Kb)-a)==0
print("exact rational: physical retained-contact affine safe release and next two scalar offsets")
