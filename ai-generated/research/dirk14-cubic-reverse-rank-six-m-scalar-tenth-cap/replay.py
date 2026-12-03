import sympy as S

T=S.Symbol("T")
Qn=S.Rational
P=16-120*T+240*T*T-140*T**3
Q=T*(1-T)*P
U=4*T*T*(1-T)*(7*T*T-8*T+2)
J=lambda f:S.Poly(f,T).integrate().as_expr()
BQ=Qn(7,6)-5*T/4
BU=Qn(1,6)-T/4
A=-T*T*(1-T)*P/12
assert S.expand(J(Q)-A-BQ*U)==0
assert S.expand(J(U)-A-BU*U)==0
e=Qn(14,15)
assert BQ.subs(T,e)==0 and BU.subs(T,e)==-Qn(1,15)
assert BQ.subs(T,0)!=0 and BQ.subs(T,1)!=0 and P.subs(T,e)!=0
for f in (Q,T*Q,U,T*U):assert J(f).subs(T,1)==0
assert S.expand(J(J(Q))-Qn(2,3)*T**3*(T-1)**3*(5*T-4))==0
t=Qn(4,5)
assert Q.subs(T,t)!=0
d=S.cancel(J(Q).subs(T,t)/Q.subs(T,t))
assert d==-Qn(2,45)
p=(T-e)*U
assert S.cancel(J(p).subs(T,t)-d*p.subs(T,t))==Qn(1024,2109375)
print("True m=m0 singular branch: next clock 4/5 and self -2/45, incompatible original (T-e)U read 1024/2109375.")
