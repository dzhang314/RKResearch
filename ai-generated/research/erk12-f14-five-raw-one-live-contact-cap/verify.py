from sympy import Integer, Rational as Q, factor, fraction, resultant, symbols
A,B,C,D,t=symbols("A B C D tau")
def eq(a,b=0):assert factor(a-b)==0,(a,b)
def u(U):
    return [(U[2]-(b+c)*U[1]+b*c*U[0])/(a*(a-b)*(a-c))
                  for a,b,c in ((A,B,C),(B,A,C),(C,A,B))]
def gate(v):
    return B**2*(A-B)*(3*C-2*B)*v[1]+C**3*(A-C)*v[2]
T=[A,B,C];U=[Integer(1)]
for j in range(2,5):U.append(factor(j*t*A*U[-1]/(1+j*t)))
P=6*A*A*t*t-2*A*(B+C)*t*(4*t+1)+B*C*(3*t+1)*(4*t+1)
Q0=(2*A*B-A*C-3*B*C)*t-B*C
eq(U[3]-((A+B+C)*U[2]-(A*B+A*C+B*C)*U[1]+A*B*C*U[0]),-A*P/((2*t+1)*(3*t+1)*(4*t+1)))
eq(gate(u(U)),-2*A*Q0/((2*t+1)*(3*t+1)))
eq(resultant(P,Q0,t),3*A*B*C**3*(A-B))
print("actual incoming/second-column comparison and exact 2-by-1 resultant")
m=3*A*A-2*A*(B+C)+B*C
g=gate(u([0,1,3*A]))
eq(g,2*(2*A*B-A*C-B*C))
eq(m+g/2,3*A*(A-C))
g=gate(u([0,0,1]))
eq(g,2*B-C)
eq(3*A-B-C-g,3*(A-B))
print("un-divided minus-one-half and minus-one-third collisions; minus-one-fourth has no three-site moments")
