from sympy import Integer, Rational as Q, factor, symbols
from flow import ordinary, from_moments

A,B,C,D,t=symbols("A B C D t")
T=[A,B,C,D];o=Integer(1)
def eq(x,y=0):assert factor(x-y)==0,(x,y)
Q0=6*A*A*t*t-2*A*(B+D)*t*(4*t+1)+B*D*(3*t+1)*(4*t+1)
G,F=ordinary(T,t,o,factor)
eq(G,-A**3*D*t**3*(A-B)/((2*t+1)*(3*t+1)*Q0))
eq(F["u"][2],-A*Q0/(C*(A-C)*(B-C)*(C-D)*(2*t+1)*(3*t+1)*(4*t+1)))
print("strict weighted four-slot flow: exact regular gate and actual live u_c factor")
for tau,mom,want,un in (
    (-Q(1,2),[0,o,3*A,6*A*A], A*A*D*(A-B)/(2*(3*A*A-2*A*(B+D)+B*D)),3*A*A-2*A*(B+D)+B*D),
    (-Q(1,3),[0,0,o,4*A],D*(A-B)/(4*(3*A-B-D)),3*A-B-D),
    (-Q(1,4),[0,0,0,o],0,o),
    (Integer(0),[o,0,0,0],0,-A*B*D)):
    G,F=from_moments(T,tau,mom,o,factor)
    eq(G,want)
    eq(F["u"][2],un/(C*(A-C)*(B-C)*(C-D)))
    for i in range(4):
        W=F["W"];e=F["e"];u=F["u"];beta=F["beta"]
        eq(sum(W[j][i]for j in range(4)),F["q"][i])
        eq(sum(W[i]),F["r"][i])
        eq(sum(T[j]*W[j][i]for j in range(4))-T[i]**3*u[i]/3,(2*D/3+beta*(D-T[i]))*e[i])
    if tau==-Q(1,4):assert all(factor(E+D*T[i]/2)==0 for i,E in enumerate(F["E"]))
print("un-divided exceptional flow at tau=-1/2,-1/3,-1/4,0: only latter two zeros")
