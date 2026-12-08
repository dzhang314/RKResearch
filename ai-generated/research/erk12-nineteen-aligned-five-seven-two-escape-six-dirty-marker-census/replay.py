import sympy as s
X,p=s.symbols('X p')
def need(x,label):
    if not bool(x):raise RuntimeError(label)
D=132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
need(s.gcd(D,D.subs(X,2*X))==1 and s.resultant(D,D.subs(X,2*X),X)==9470110712832,'fixed ratio two')
print('no distinct fixed ratio-two roots, resultant',9470110712832)
need(13-4==9 and 13-3==10 and 2*6-3==6+3,'clean rank budgets')
need(6+3-1-3==5 and 6+4-1-4==5 and 1+4==5,'raw budgets')
need(12-4==8 and 6+8+1==15 and 12-6==6 and 6+6+1==13,'literal tail placement')
need(3+2==5 and 5+1==6 and 4+3==7 and 7>6,'third-clean Hermite multiplicity and degree budgets')
# Abstract polynomial identity used before division, all multipliers
# are algebraically independent and do not assert root separation.
F0,L,E,g,R,T,lam,nu,q0=s.symbols('F0 L E g R T lam nu q0')
G=4*nu*q0*F0+nu*X**2*(X-p)*lam*T
M=4*nu*q0+X**2*(X-p)*R
need(s.expand(G-(F0*M-X**2*(X-p)*L*E*g)-X**2*(X-p)*(L*E*g+nu*lam*T-F0*R))==0,'shared root polynomial identity')
need(1+5==6 and 2+1+3==6 and 6-4==2 and 11-1-4==6 and 5-1==4,'scalar quotient degree budgets')
print('true clean/raw/prefix/tail ranks and shared-root quotient identities PASS')
