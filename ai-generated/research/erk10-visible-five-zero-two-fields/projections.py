import sympy as S
X,p,c,y,z=S.symbols('X p c y z')
R=S.Rational
def J(f):
    return sum(coef/R(k[0]+1) for k,coef in S.Poly(f,X).terms())
T=X*(1-X)*(X-p)*(X-2*p)
mom=[S.expand(J(X**j*T)) for j in range(6)]
A=S.Matrix(3,3,lambda i,j:mom[i+j])
det=S.factor(A.det())

C=S.expand(X**3*det+sum(a*X**j for j,a in enumerate(A.adjugate()*(-S.Matrix(mom[3:])))))
_, C=S.Poly(C,X,p).primitive()
C=C.as_expr()
den=S.Poly(C,X).LC()
assert S.degree(den,p)==6
assert S.degree(S.gcd(det,(A.adjugate()*S.Matrix(mom[3:]))[0]),p)==0
V=S.expand(X*(X-1)*(X-p)*(X-2*p)*C)
B=S.expand(sum(a*sum(z**k/R(i-k) for k in range(i)) for (i,),a in S.Poly(V,X).terms() if i))
Q=S.expand(C.subs(X,p*c))
R_raw=S.expand(8*B.subs(z,2*p)-c**2*(3*c**2-15*c+20)*B.subs(z,p*c))
R_mask=S.fraction(S.cancel(S.rem(R_raw,Q,c)))[0]
F_mask=S.factor_list(S.resultant(Q,R_mask,c),p)[1]
assert sorted((S.degree(f,p),m) for f,m in F_mask)==[(1,6),(6,2),(9,1),(21,1)]
mask={}
for f,m in F_mask:
    k=S.degree(f,p)
    if k==1: assert S.rem(p,f,p)==0
    if k==6: assert S.rem(den,f,p)==0
    if k==9: assert S.rem(C.subs(X,2*p),f,p)==0
    if k==21: mask['21m']=[int(S.Poly(f,p).nth(i)) for i in range(22)]

from flint import fmpz_mpoly_ctx
Fctx=fmpz_mpoly_ctx.get(('p','c','y'),'lex')
fp,fc,fy=Fctx.gens()
def ff(a):
    return Fctx.from_dict({mon:int(k) for mon,k in S.Poly(a,p,c,y).terms()})
BP=lambda v:ff(S.expand(420*B.subs(z,v)))
Bp,B2,Bc,By=map(BP,(p,2*p,p*c,p*y))
P1=4*fc**2*fy**2*(fy-fc)*(fc-2)**2*(fy-2)**2
P2=-fc**2*fy**2*(fy-fc)*(fc-1)*(fy-1)*(2*fc*fy-5*fc-5*fy+12)
Pc=-4*fy**2*(fy-2)**2*(fy-1)
Py=4*fc**2*(fc-2)**2*(fc-1)
G=P1*B2*Bc*By+2*P2*Bp*Bc*By+Pc*fc*B2*Bp*By+Py*fy*B2*Bp*Bc
Qc,Qy=ff(Q),ff(Q.subs(c,y))
D,rem=divmod(Qy-Qc,fy-fc)
assert not rem

U=D.resultant(G,'y')
total=Qc.resultant(U,'c')
orig,F=total.factor()
assert tuple(map(int,total.degrees()))==(765,0,0)
assert sorted((int(a.degrees()[0]),m) for a,m in F)==[(1,4),(1,177),(5,4),(6,71),(9,4),(9,4),(21,2),(24,1)]
data={}
for a,m in F:
    degree=int(a.degrees()[0]); di=a.to_dict()
    f=sum(p**i*int(di.get((i,0,0),0)) for i in range(degree+1))
    if degree==1: assert S.rem(p*(2*p-1),f,p)==0
    if degree==5: assert S.rem(C.subs(X,0),f,p)==0
    if degree==6: assert S.rem(den,f,p)==0
    if degree==9: assert S.rem(C.subs(X,p)*C.subs(X,2*p),f,p)==0
    if degree==24: assert S.rem(S.discriminant(C,X),f,p)==0
    if degree==21: data['21o']=[int(di.get((i,0,0),0)) for i in range(22)]
Fm=sum(a*p**i for i,a in enumerate(mask['21m']))
Fo=sum(a*p**i for i,a in enumerate(data['21o']))
assert S.degree(S.gcd(Fm,Fo),p)==0
data.update(mask)

from pathlib import Path
import json
out=Path(__file__).with_name('projection-factors.json')
assert data==json.loads(out.read_text())
print('fixed projections: mask degree 21, ordinary distinct degree 21')
