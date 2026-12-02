"""Independent exact pure LR and L(YR) tests at the rank-two after-three origin."""
from sympy import QQ, Poly
from sympy.polys.fields import field
from flint import fmpz_mpoly_ctx

F,t,w,a,b=field('t w a b',QQ)
Z,O=F(0),F(1)
c=1-a-b
p=[c,b,a]
D=[-t*w,t+w+t*w,-(1+t+w),O]
E=[Z]+D
def I(p):return [Z]+[u/(i+1)for i,u in enumerate(p)]
def rem(p):
    q=list(p)
    for j in range(len(q)-1,1,-1):
        v=q[j]/a
        q[j-1]-=b*v;q[j-2]-=c*v
    return q[:2]
def det(x,y):return x[0]*y[1]-x[1]*y[0]
U=[(p[i]if i<len(p)else Z)+c*u/(t*w)for i,u in enumerate(D)]
assert U[0]==0
P=I([Z]+p)
V=I(U)
d=rem(E)
G0,G1=[det(rem(q),d)for q in (V,P)]
M=fmpz_mpoly_ctx.get(['t','w','a','b'])
T,W,A,B=M.gens()
C=1-A-B
def fl(f):
    q=Poly(f.as_expr(),*[v.as_expr()for v in (t,w,a,b)])
    assert all(n.q==1 for _,n in q.terms())
    return M.from_dict({m:int(n)for m,n in q.terms()})
lo=A*(B*B+B*C-3*A*C)*T+A*C*(3*C+B)
hi=A*C*(3*C+B)*T+C*C*(3*A+2*B)
S=lo*W+hi
assert fl(G1.numer)==-C*S
g=fl(G0.numer)
assert g.degrees()[1]==2
coef=[{}for i in range(3)]
for (i,j,k,l),u in g.to_dict().items():
    coef[j][i,0,k,l]=int(u)
G=sum(M.from_dict(v)*(-hi)**j*lo**(2-j)for j,v in enumerate(coef))
assert G==6*A*B*(A*T*T+B*T+C)**2*C**4
# Constant reciprocal: the actual U primitive modulo the four scalar nodes.
P0=I([O+u/(t*w) if i==0 else u/(t*w) for i,u in enumerate(D)])
assert P0[1]==0
assert P0[3]+(1+t+w)*P0[4]==-(1+t+w)/(12*t*w)
print('True L(YR) determinant is -c times the common fourth gate, with no nominal replacement')
print('Independent true LR determinant after w elimination is 6ab p(t)^2 c^4')
print('Constant reciprocal true LR cubic coefficient forces 1+t+w=0')
