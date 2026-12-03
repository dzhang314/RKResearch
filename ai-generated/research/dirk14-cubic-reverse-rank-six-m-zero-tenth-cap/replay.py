import sympy as S
t,e,b,d,mu=S.symbols("t e b d mu")
Qn=S.Rational
P=lambda t:16-120*t+240*t*t-140*t**3
Q=t*(1-t)*P(t)
U=4*t*t*(1-t)*(7*t*t-8*t+2)
J=lambda H:S.Poly(H,t).integrate().as_expr()
n0=-P(t)*t*t*(1-t)/12
bq=lambda e:Qn(7,6)-5*e/4
bu=lambda e:Qn(1,6)-e/4
for H in (Q,t*Q,U,t*U):
    assert J(H).subs(t,1)==0
assert S.expand(J(Q)-n0-bq(t)*U)==0
assert S.expand(J(U)-n0-bu(t)*U)==0
assert S.expand(J(J(Q))-2*t**3*(t-1)**3*(5*t-4)/3)==0
assert S.expand(J(J(U))+2*t**4*(t-1)**3/3)==0
assert S.degree(S.gcd(Q,U),t)==2 and S.degree(S.gcd(P(t),U),t)==0

a=-e**2*(1-e)/(12*mu)
D=lambda e,d:12*d*d+(4*e-2)*d+e*(1-e)
# Original two homogeneous ninth-row compatibilities, before taking any ratio.
MM=S.Matrix([[a-d*e*(1-e)/mu,bq(e)],[a,bu(e)-d]])
assert S.cancel(MM.det()-e*(1-e)*D(e,d)/(12*mu))==0
assert bq(0)!=0 and bq(1)!=0
assert (16*e*e-16*e+1).subs(e,Qn(4,5))==-Qn(39,25)

X=(t-e)*Q
Y=(t-e)*U
Z=b*Q-U
K=7*t*t-7*t+2
A=75*t**3-158*t*t+113*t-28
E=t*(5*t*t-4*t+1)/K
assert S.expand(4*K-7*(2*t-1)**2-1)==0
f12=S.expand(J(X)*Y-J(Y)*X)
assert S.cancel(f12-Qn(32,3)*t**4*(t-1)**4*(t-e)*K*(E-e))==0
f13=S.factor((J(X)*Z-J(Z)*X).subs(e,E))
assert S.cancel(f13-Qn(2,3)*t**4*(t-1)**4*P(t)*(b*(5*t-4)+t))==0
assert S.cancel(bq(E)+A/(12*K))==0
g=S.cancel(D(E,bq(E)*(-t/(5*t-4))-E/12))
assert S.cancel(g+2*t*t*(t-1)**2*A/(3*(5*t-4)**2*K**2))==0
print("Undivided first paired primitive, same-clock exclusion and the guarded regular nonzero-P tenth obstruction.")

# If P(t)=0, read with the other nonzero actual input, not the vanished Q(t).
f23=S.expand(J(Y)*Z-J(Z)*Y)
assert S.rem(S.expand(f23-U*(J(J(U))-b*(t-e)*J(Q))),P(t),t)==0
B=S.cancel(J(J(U))/((t-E)*J(Q)))
assert S.cancel(B+t*K/((2*t-1)*(5*t-2)*(7*t-6)))==0
assert S.degree(S.gcd(S.fraction(B)[1],P(t)),t)==0
assert S.degree(S.gcd(J(Q),P(t)),t)==0
raw=S.factor(S.fraction(S.cancel(D(E,bq(E)*B-E/12)))[0])
R8=15925*t**8-66318*t**7+117897*t**6-117014*t**5+71024*t**4-27036*t**3+6316*t*t-832*t+48
assert S.expand(raw+t*A*R8)==0
assert S.degree(S.gcd(raw,P(t)),t)==0
print("On a true zero of P(t), the nonvanishing U read excludes the entire branch by exact quotient gcd.")

# Original denominator-zero case.
e0=Qn(14,15)
d0=-e0/12
assert bq(e0)==0 and bu(e0)-d0==Qn(1,90)
assert P(e0)!=0 and S.degree(S.gcd(A,P(t)),t)==0
assert e0/(12*(bu(e0)-d0))==7
assert A.subs(t,Qn(7,9))!=0
print("Original BQ pole tested without dropping a cleared relation; it would require e=14/15 and the incompatible t=7/9.")
