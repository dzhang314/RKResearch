"""Exact true F7 ranks and chronological resultants for the one-fold full-U veto."""
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
from fractions import Fraction as Q
from flint import fmpz_mpoly_ctx,fmpz_poly
import sympy as S

old=Path(__file__).resolve().parents[1]/'erk12-twenty-rough-five-signed-mixed-lock'/'verify.py'
spec=spec_from_file_location('rough_five_base',old)
V=module_from_spec(spec)
spec.loader.exec_module(V)
X=V.X

def actual():
    A=[list(map(Q,b.split()))for b in ('','1/4','1/8 1/8','0 -1/2 1',
       '3/16 0 0 9/16','-3/7 2/7 12/7 -12/7 8/7')]
    b=[Q(a,90)for a in (7,0,32,12,32,7)]
    Phi=V.phi(A)
    assert all(V.dot(b,Phi(t))==Q(1,V.fac(t))for ts in V.levels[:5]for t in ts)
    c=V.mat(A,[Q(1)]*6)
    A.append(b)
    data=[V.ek(0,7),V.ek(6,7),b+[Q(0)],[a*d for a,d in zip(b,c)]+[Q(0)]]
    D=V.solve([[Q(j==0)for j in range(4)],[Q(1)]*4,
               [Q(1,j+1)for j in range(4)],[Q(1,j+2)for j in range(4)]],data)
    Phi=V.phi(A)
    def rho(t):
        n=V.size(t)
        z=V.mat(D,Phi(t))+[Q(0)]*2
        return [Q(j==n-1)*Q(n,V.fac(t))-a for j,a in enumerate(z)]
    assert all(not any(rho(t))for ts in V.levels[:4]for t in ts)
    H=[rho(t)for t in V.levels[4]]
    G=[rho(t)for t in V.levels[5]if len(t)>1]
    assert all(V.at(f,0)==V.at(f,1)==0 for f in H+G)
    assert all(f[-1]==0 and V.integral(f)==0 for f in H)
    assert [V.rkrows(F)for F in (H,G,H+G)]==[2,3,4]
    print('Literal F7: true through size four; ranks 2 / 3 / 4 in actual H / nonunary six / combined U.')

def endpoint():
    G=V.jac(5)
    F=V.jac(4)
    assert S.gcd(G,F)==1 and G.subs(X,0)!=0 and G.subs(X,1)==S.Rational(1,132)
    assert V.im(X*G)==S.Rational(1,5544)
    assert all(V.im(X*(1-X)*(X*G)*X**i)==0 for i in range(4))
    a,G,l,m,k,C,A,q=S.symbols('a G l m k C A q')
    u=a-l*G
    H=(1-l/m)*k-u/m
    Sq=G*u+l*k*k+m*(H*H-k*k)
    assert S.cancel(m*l*Sq-(m*a*u-(m-l)*(l*k+u)**2))==0
    assert S.cancel(Sq.subs(m,l)-u*a/l)==0
    assert S.cancel((l*k*k+m*((1-l/m)**2-1)*k*k)-l*(l/m-1)*k*k)==0
    assert S.cancel((G*(A-l*C)+(l-m)*k*q+m*H*((1-l/m)*q+(l*C-A)/m))
                    -((G-H)*(A-l*C)+m*(1-l/m)*(H-k)*q))==0
    print('True endpoint scalar/matched square, singular mass split, and mixed incidence checked.')

def elimination():
    p,l=S.symbols('p l')
    G,F=[S.Poly(V.jac(j),X).clear_denoms()[1].as_expr()for j in (5,4)]
    P=X*X*(X-1)**2
    at=lambda f,z:f.subs(X,z)
    def exactdiv(a,b):
        q,r=S.div(S.expand(a),S.expand(b),X)
        assert not r
        return q
    L=at(P,l)
    Gl=at(G,l)
    Gp=at(G,p)
    p1=exactdiv(G*L**2-Gl*P*(L-(X-l)*at(S.diff(P,X),l)),X-l).subs(X,p)
    g=X*(X-1)*(X-p)*(X-l)
    J=[S.integrate(g*X**i,X)for i in (0,1)]
    R=[exactdiv((p-l)*Gp*Gl*H-G*((p-X)*Gp*at(H,l)+(X-l)*Gl*at(H,p)),
                (X-p)*(X-l)) for H in J]
    R.append(exactdiv(S.det(S.Matrix([[at(G,z),z*at(G,z),at(F,z)]for z in [l,p,X]])),
                      (X-p)*(X-l)))
    C=fmpz_mpoly_ctx.get(['X','p','l'])
    def lift(a):
        b=S.Poly(a,X,p,l).clear_denoms()[1].primitive()[1]
        return C.from_dict({k:int(w)for k,w in b.terms()})
    gl=lift(l*(l-1)*Gl)
    gp=lift(p*(p-1)*(p-l)*Gp)
    def stripped(a):
        v=C.constant(1)
        for f,e in a.factor()[1]:
            if gl % f and gp % f:
                v*=f**e
        return v
    P1=stripped(lift(p1))
    Qr=[stripped(lift(q))for q in R]
    assert P1.degrees()[1]==4 and [q.degrees()[0]for q in Qr]==[4,4,4]
    final=[]
    for i,j in [(0,1),(0,2),(1,2)]:
        inter=stripped(Qr[i].resultant(Qr[j],'X'))
        z=P1.resultant(inter,'p')
        assert z and z.degrees()[:2]==(0,0)
        k=z.to_dict()
        final.append(fmpz_poly([k.get((0,0,i),0)for i in range(z.degrees()[2]+1)]))
    assert [z.degree()for z in final]==[196,160,160]
    J0=fmpz_poly([int(S.Poly(G,X).nth(j))for j in range(6)])**12
    def coeff(x):
        return tuple(int(x[j])for j in range(x.degree()+1))
    for i in range(3):
        for j in range(i):
            q=final[i].gcd(final[j])
            assert q.degree()==60
            v,w=coeff(q),coeff(J0)
            assert all(x*w[-1]==y*v[-1]for x,y in zip(v,w,strict=True))
    print('Three guarded eliminants degrees 196 / 160 / 160. Pairwise exact gcd: G5(l)^12 up to scale.')

if __name__=='__main__':
    actual()
    endpoint()
    elimination()
