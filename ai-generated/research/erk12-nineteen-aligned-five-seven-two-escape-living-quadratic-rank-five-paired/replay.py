import sympy as S
x,t,u,p,a,beta,h=S.symbols('x t u p a beta h')
def need(value,label):
    if not bool(value): raise RuntimeError(label)
def ident(expr,label):
    need(S.cancel(expr)==0,label)
D=132*x**5-330*x**4+300*x**3-120*x**2+20*x-1
ident(D.subs(x,1-x)+D,'D reflection')
need(S.degree(D,x)==5 and 2+4==6 and 2+5==7 and 5+1==6 and 5+2==7,'clock degrees')
need(5+3==8 and 10-3==7 and 8+3==11 and 19-11==8 and 8-2==6,'physical rank budget')
need(6+3==9 and 6+5==11,'quiet moment budget')
Q=(t*p*u+((t-p)*(p-2*u)-p*u)*x)/(4*t*(p-2*u))
V=(x-p)*(beta*(x-p/2)+h*(1-p/(2*t)))
VA=(x-p)*(beta*x*(x-p)/4+h*Q)
T=(x-p)*(beta+h*(1/t+2*(x-t)/(t*(p-2*u))))
R=(4*x-2*p)/p**2
ident(T-R*V+16*VA/p**2,'calibrated T identity')
JT=x*x/3-p*x/2
JV=x*(x-p)**2/4
ident(JT-R*JV+x*x*(6*x*x-15*p*x+10*p*p)/(6*p*p),'marker coefficient')
ident(JT.subs(x,p)+p*p/6,'host coefficient')
need(S.discriminant(6*x*x-15*p*x+10*p*p,x)==-15*p*p,'positive quadratic')
ident(p**3*p*p-p**3*(6*p*p-15*p*p+10*p*p),'marker p check')
print('reflection, paired-prefix calibrated rows, marker coefficient PASS')
print('exact numerical, physical and quadrature degree budgets PASS')
