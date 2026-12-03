import sympy as S
Y,a,b,c,x,y=S.symbols("Y a b c x y")
def J(P,t):
    I=S.Poly(P,Y).integrate()
    return I.eval(t)-I.eval(0)
def eq(f,g):assert S.expand(f-g)==0
P=Y*(Y-y)*(Y-a)
eq(J(P,y),y**3*(2*a-y)/12)
eq(J(Y*P,y),y**4*(5*a-3*y)/60)
eq(J(Y*P,y).subs(a,y/2),-y**5/120)
print("The true degree-three and degree-four short hull cannot both integrate to zero.")

P4=Y*(Y-a)*(Y-b)*(Y-c)
K=3*a*a-5*a*(b+c)+10*b*c
eq(J(P4,a),-a**3*K/60)
Tb=3*x*x-5*x*(a+c)+10*a*c
Ta=3*x*x-5*x*(b+c)+10*b*c
eq(J(Y*(Y-x)*(Y-b)*(Y-c),x),-x**3*Ta/60)
eq(Ta-Tb,(a-b)*(5*x-10*c))
eq(Ta.subs(x,2*c),2*c*c)
print("The fourth return and the sole possible fourth missing tap have the stated exact quadratics.")

P=Y*(Y-x)*(Y-y)
F=J(P,x)*J(Y*P,y)-J(P,y)*J(Y*P,x)
eq(F,x**3*y**3*(x-y)**3/120)
print("Two distinct fifth/fourth pure receivers contradict the literal scalar moment determinant.")

P=Y*(Y-x)*(Y-a)
L=P*(Y-c)
R=P*(Y-b)
F=J(L,a)*J(R,x)-J(R,a)*J(L,x)
eq(F,-a**3*x**3*(x-a)**3*(b-c)/120)
print("A fifth returning pair contradicts the undivided literal pooled/marked determinant.")
