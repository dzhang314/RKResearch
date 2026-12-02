"""Actual shifted moments at the receiving zero; live and honest next exits."""
from sympy import Matrix, Poly, QQ, expand, factor, integrate, resultant, symbols
from sympy.polys.fields import field
K,l,v,h=field('l v h',QQ)
o=K(1)
def after(m,i,j):
    C=[h]
    for n in m[:4]:C.append(v*C[-1]+n)
    b=[u/(k+1)for k,u in enumerate(C)if k]
    det=m[i]*m[j+1]-m[j]*m[i+1]
    assert det
    a=(m[j+1]*b[i]-m[i+1]*b[j])/det
    d=(m[i]*b[j]-m[j]*b[i])/det
    return [b[k]-a*m[k]-d*m[k+1]for k in range(4)if k not in (i,j)]
m=[o]
for k in range(1,5):m.append(m[-1]*(k+1)*l/((k+1)*l-1))
for n,i,j,receipt in ((m,0,1,48*l**5*v*(2*l-1)*(v-1)),
 (list(map(K,[0,1,3,6,10])),0,1,4*v*(v-1)),
 (list(map(K,[0,0,1,4,10])),1,2,v*(v-1))):
    A,B=after(n,i,j)
    assert K.from_expr(resultant(A.numer.as_expr(),B.numer.as_expr(),h.as_expr()))==receipt
print('F(0)=0: actual shifted first-four/five scalar resultants for regular, half and third cases')

# The live fifth of the genuine m=2 origin-fourth branch.
Q,a,z,r,b,c=field('a z r b c',QQ)
m=[a,Q(0),Q(1),Q(0),Q(0)]
S=[r]
for k in range(4):S.append(z*S[-1]+m[k])
P=[S[k]/(k+1)-b*m[k-1]-c*m[k]for k in range(1,5)]
assert P[3]==z*S[3]/5
assert P[2]==S[3]/4-b
assert P[0]==S[1]/2-a*b
assert S[3]==z*z*S[1]+1
print('Live fifth m=2: S4=xS3=0 makes b0=0 and forces S3=M2, not 0')

X,A,B,x,T,k=symbols('X A B x T k')
nod=Poly(X**3-A*X**2-B,X)
assert Poly((X-A)*X**2,X).rem(nod).as_expr()==B
assert expand(Poly(X**4,X).rem(nod).as_expr()-(A*X**3+B*X-nod.as_expr()*A))==0
# More directly, the exact donor identity for the actual Y^4 values.
assert Poly(X**4-A*X**3-B*X,X).rem(nod).is_zero
# At the honest fifth the true receiver of R1 has zero and forces x²=-2B/A.
J=A*x**4/4+B*x*x/2
assert expand(J-A*x*x*(x*x+2*B/A)/4)==0
assert expand(integrate(T*T*(T-1)*(T-k)**2,(T,0,1))+(k-QQ(3,5))**2/12+QQ(1,300))==0
print('Honest next m=2: true quartic pure primitive forced zero; actual scalar terminal-killing integral strictly negative')
