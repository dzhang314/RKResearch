"""Exact guarded scalar pair eliminants; no cache or rounded coefficients."""
from flint import fmpz_mpoly_ctx,fmpz_poly
import sympy as S
X,r,p=S.symbols('X r p')
e=2*r/3
G=132*S.Poly(S.jacobi(5,1,1,2*X-1),X).monic().as_expr()
F=42*S.Poly(S.jacobi(4,1,1,2*X-1),X).monic().as_expr()
g=lambda z:G.subs(X,z)
f=lambda z:F.subs(X,z)
D=f(e)*g(r)-f(r)*g(e)
N=S.cancel((D*(X-e)-(r-e)*g(r)*f(e))*G+(r-e)*g(e)*g(r)*F)
NM=S.Poly(N,X,r).clear_denoms()[1].primitive()[1].as_expr()
Q,rem=S.div(NM,(X-e)*(X-r),X)
assert not rem
ctx=fmpz_mpoly_ctx.get(['X','p','r'])
def Z(h):
    return ctx.from_dict({k:int(v)for k,v in S.Poly(h,X,p,r).clear_denoms()[1].primitive()[1].terms()})
def strip(p,gg):
    out=ctx.constant(1)
    for f,k in p.factor()[1]:
        if gg%f:out*=f**k
    return out
guard=Z(D*r*(r-1)*(2*r-3)*g(e)*g(r)*NM.subs(X,0)*NM.subs(X,1))
Qm=strip(Z(Q),guard)
Q=S.sympify(str(Qm).replace('^','**'))
def poly(p):
    d=p.to_dict()
    assert all(i==j==0 for i,j,k in d)
    return fmpz_poly([d.get((0,0,i),0)for i in range(p.degrees()[2]+1)])
facs=[]
for case,z in [('p=e',9*r/8),('q=e',7*r/5)]:
    P=poly(strip(Z(Q.subs(X,z)),guard))
    assert [(m.degree(),k)for m,k in P.factor()[1]]==[(12,1)]
    facs.append((case,P))
T1=Z(Q.subs(X,p))
T2=Z(S.expand(sum(S.Poly(Q,X).nth(i)*(r*(3*p-5*r))**i*(2*p-4*r)**(4-i)for i in range(5))))
assert T1.degrees()[1]==T2.degrees()[1]==4
RES=poly(strip(T1.resultant(T2,'p'),guard))
assert RES.degree()==96
factors=[(m,k)for m,k in RES.factor()[1]]
assert sorted((m.degree(),k)for m,k in factors)==[(12,1),(12,1),(72,1)]
print('Two exceptional one-designated-clock factors of degree 12; both-quartic guarded factors 12, 12, 72.')

def entries(m):
    return [(tuple(map(int,k)),str(v))for k,v in m.to_dict().items()]
TICKET={'T1':entries(T1),'T2':entries(T2),'P':[(case,list(P.coeffs()))for case,P in facs],
        'R':[(list(m.coeffs()),int(k))for m,k in factors]}
