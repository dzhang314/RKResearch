"""Exact singular/zero-spike exclusions when the true old horizon is last."""
from math import lcm,prod
from itertools import permutations
from flint import fmpz_poly,fmpz_mpoly_ctx,nmod_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
import sympy as S

l,r,t,Y=S.symbols("l r t Y")
Q=S.Rational
G=lambda x:x**5-5*x**4/2+Q(25,11)*x**3-Q(10,11)*x*x+5*x/33-Q(1,132)
G4=lambda x:x**4-2*x**3+Q(4,3)*x*x-x/3+Q(1,42)
D=S.cancel((G4(l)*G(r)-G4(r)*G(l))/(r-l))
Num=D*(Y-l)*G(Y)+G(r)*(G(l)*G4(Y)-G4(l)*G(Y))
m0=S.cancel(Num.subs(Y,t)/((t-l)*(t-r)))
Sv=lambda x:x*x*(x-r)**2
Is=lambda x:x**5/5-r*x**4/2+r*r*x**3/3
f0=S.cancel((G(l)*(Is(t)-Sv(t)*(t-l))-G(t)*Is(l))/(t-l))
ctx=fmpz_mpoly_ctx.get(("t","l","r"))
def prim(f):return S.Poly(f,t,l,r,domain=S.QQ).clear_denoms()[1].primitive()[1].as_expr()
def ff(fr):return ctx.from_dict({k:int(v)for k,v in S.Poly(fr,t,l,r,domain=S.ZZ).terms()})
def rr(f):return sum(int(k)*l**i*r**j for (a,i,j),k in f.to_dict().items())
M,F=prim(m0),prim(f0)
m,f=ff(M),ff(F)
assert m.degrees()==(4,4,4) and f.degrees()==(4,5,2)

def candidate():
    k0=S.cancel((G(r)*l**3*(6*l*l-15*r*l+10*r*r)-G(l)*r**5)/(r-l))
    assert S.cancel(f0.subs(t,r)+k0/30)==0
    F1=S.cancel((f0-f0.subs(t,r))/(t-r))
    assert S.Poly(F1,t).degree()==3
    assert S.cancel(F1*(t-r)-f0+f0.subs(t,r))==0
    K=ff(prim(k0))
    assert K.degrees()==(0,4,6)
    R=m.resultant(ff(prim(F1)),'t')
    assert R.degrees()==(0,32,32)
    c,fs=R.factor()
    assert len(fs)==1 and fs[0][1]==1 and R==c*fs[0][0]
    R=fs[0][0]
    Z=K.resultant(R,'r')
    co=Z.to_dict()
    assert all(i==k==0 for i,j,k in co)
    v=fmpz_poly([co.get((0,j,0),0)for j in range(Z.degrees()[1]+1)])
    assert v.degree()==304
    c,fs=v.factor()
    assert v==c*prod(g**m for g,m in fs)
    assert sorted((g.degree(),m)for g,m in fs)==[(1,32),(1,48),(4,32),(96,1)]
    H=S.Poly(l*G(l),l,domain=S.QQ).clear_denoms()[1].primitive()[1]
    H=fmpz_poly([int(v)for v in reversed(H.all_coeffs())])
    live=[g for g,m in fs if H%g!=0]
    J,=live
    assert J.degree()==96
    C=fmpz_mpoly_ctx.get(('l','r'))
    wo=lambda a:C.from_dict({(j,k):c for (i,j,k),c in a.to_dict().items()})
    return J,wo(R),wo(K)
def red(P,x,k):
 p=[0]*(P.degrees()[1]+1)
 for (i,j),a in P.to_dict().items():p[j]=(p[j]+int(a%k)*pow(x,i,k))%k
 return nmod_poly(p,k)
def base(K,l,r):
 P=fq_default_poly_ctx(K);X=P.gen();e=K(1)
 G=X**5-e*5/2*X**4+e*25/11*X**3-e*10/11*X**2+e*5/33*X-e/132
 H=X**4-2*X**3+e*4/3*X**2-e/3*X+e/42
 if r==l or r==1 or l==1 or any(x.is_zero() or G(x).is_zero()for x in (r,l)):return "old clock",
 d=H(l)*G(r)-H(r)*G(l)
 if d.is_zero():return "d",
 ep=(r-l)*G(l)*G(r)/d
 h=l+(r-l)*G(r)*H(l)/d
 N=(X-h)*G+ep*H
 if N(0).is_zero() or N(1).is_zero() or N.gcd(N.derivative()).degree():return "mesh",
 M,rr=divmod(N,(X-l)*(X-r))
 assert rr.is_zero() and M.degree()==4
 return P,X,G,N,M
def test(k,l):
 A,B=red(a,l,k),red(b,l,k)
 if A.degree()!=a.degrees()[1] and B.degree()!=b.degrees()[1]:return "lc",
 g=A.gcd(B)
 if not g.degree():return "empty",
 matches=[]
 for f,m in g.factor()[1]:
    j=f.degree();co=[int(v)for v in f.coeffs()]
    K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(k)(co),var='r')
    r=K.gen();U=base(K,K(l),r)
    if isinstance(U[0],str):return U
    e=lcm(*(c.degree()for c,m in U[-1].factor()[1]))
    if e>1:
       K=fq_default_ctx(k,degree=j*e,var='z')
       rr=fq_default_poly_ctx(K)(co).roots();assert len(rr)==j
       r=rr[0][0]
       U=base(K,K(l),r)
       assert not isinstance(U[0],str)
    P,X,G,N,M=U; ell=K(l); z=K(0); e1=K(1)
    roots=[d for d,m in M.roots()]
    assert len(roots)==4
    g1=G(1)
    assert all(not G(x).is_zero() for x in roots)
    def I(h):return P([z]+[c/(i+1)for i,c in enumerate(h.coeffs())])
    a1=b1=c1=0
    ss=1-r
    F=lambda t:G(ell)*(t**5/5-r*t**4/2+r*r*t**3/3-t*t*(t-r)**2*(t-ell))-G(t)*(ell**5/5-r*ell**4/2+r*r*ell**3/3)
    for p,q in permutations([1-x for x in roots],2):
      f=X*(X-1)*(X-p)*(X-ss)
      f0,f1=I(f),I(X*f)
      def U(x,i):return g1*i(x)-x*G(x)*i(1)
      if not (U(p,f0)*U(q,f1)-U(p,f1)*U(q,f0)).is_zero():continue
      a1+=1
      for t in roots:
       if t==1-p or t==1-q or not F(t).is_zero():continue
       b1+=1
    if b1:return "live",j,e,a1,b1
    matches.append((j,e,a1,b1))
 return tuple(matches),g.degree()

def irred(a):
    assert a.content()==1 and a.degree()==96
    poss=(1<<96)-2
    for p in (13,17,19,23):
        u=nmod_poly([int(v%p)for v in a.coeffs()],p)
        assert u.degree()==96
        c,fs=u.factor()
        assert u==c*prod((r**m for r,m in fs),start=nmod_poly([1],p))
        q=1
        for r,m in fs:
            for _ in range(m):q |= q<<r.degree()
        poss&=q
    assert poss==0

if __name__=='__main__':
    # The singular paired pivot is already the pure-last obstruction.
    s,g,gs,k,u,v,sigma,eta=S.symbols('s g Gs k U V xi eta')
    assert S.cancel(G(1-s)+G(s))==0
    # g*xi+k*eta=I_1 h, eta=−I_s h−xi*s*G(r), G(r)=−G(s).
    assert S.expand((g*sigma+k*eta).subs(eta,-v+sigma*s*gs)
                    -((g+k*s*gs)*sigma-k*v))==0
    assert S.cancel((u+k*v).subs(k,-g/(s*gs))-(u-g*v/(s*gs)))==0
    print('singular paired pivot forces the forbidden pure-last primitive')

    J,a,b=candidate()
    irred(J)
    p,l0=19,16
    Jbar=nmod_poly([int(v%p)for v in J.coeffs()],p)
    assert Jbar.degree()==96 and Jbar(l0)==0 and Jbar.derivative()(l0)!=0
    Rbar,Kbar=red(a,l0,p),red(b,l0,p)
    assert Rbar.degree()==32 or Kbar.degree()==6
    assert Rbar.gcd(Kbar)==nmod_poly([15,1],p)
    K=fq_default_ctx(p,degree=1)
    result=base(K,K(l0),K(4))
    assert not isinstance(result[0],str)
    roots=[int(z)for z,m in result[-1].roots()]
    assert sorted(roots)==[3,7,13,17]
    assert test(p,l0)==(((1,1,0,0),),1)
    print('k=0 exact live label degree 96; place (19,l=16,r=4); 12 late masks, none zero')
    print('PASS: both last-r exceptional exits')
