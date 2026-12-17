"""Exact living-origin reverse-equal ejection, with the true shadow read."""

import sympy as S
from sympy.polys.rings import ring
from sympy.polys.agca.extensions import FiniteExtension
D=lambda y:132*y**5-330*y**4+300*y**3-120*y*y+20*y-1
X=S.symbols('X')

def exact(mid):
 zz=S.symbols('z')
 K=S.QQ if mid else S.QQ.algebraic_field(S.CRootOf(66*zz**4-132*zz**3+84*zz**2-18*zz+1,0))
 z=K(1)/2 if mid else K.unit
 A,l,k=ring('l,k',K);W,x=ring('x',A);W0,x0=ring('x0',K)
 h=K(1)/2
 x0B=x0*x0*(x0-1)**2; q=5*x0*x0-5*x0+1
 p1=x0B*(x0-h)
 ff=x0*z*D(x0*z)
 J=lambda f:W0.from_dict({(i+1,):v/(i+1) for (i,),v in f.items()})
 def lift(v):return W.from_dict({i:A(w) for i,w in v.items()})
 def ev(f,t):return sum((A(t)**i*w for (i,),w in f.items()),A.zero)
 j1=J(p1); w=x0*x0*(x0-1)*(x0-h); fr=ff.rem(q)
 fb=fr(h);bb=fr.get((1,),K.zero)
 Ta=(x-1)*(-25*k*bb+(A(K(-2)/3)-500*k*fb)*(x-A(h)))
 H=lift(j1)-k*lift(ff)
 Ph=(H-lift(w)*Ta).exquo(x*(x-1)*lift(q))
 assert Ph.degree()==2
 def prem(g,p,m):
    lead=p.LC; q=W.zero
    for i in range(m,p.degree()-1,-1):
        v=g.get((i,),A.zero)*x**(i-p.degree())
        q=lead*q+v;g=lead*g-v*p
    return q,g
 d,b,c0=Ph.LC,Ph.get((1,),A.zero),Ph.get((0,),A.zero)
 ww=prem(lift(w),Ph,4)[1]
 a1,a0=ww.get((1,),A.zero),ww.get((0,),A.zero)
 dD=d*a0*a0-b*a0*a1+c0*a1*a1
 adj=d*a0-b*a1-(d*a1)*x
 tm=d*d*dD
 qinv,_,gg=w.gcdex(q);assert gg==W0.one
 qqinv=lift(qinv)
 def uh(F):
    u0=-(F*qqinv).rem(lift(q))
    v=(F+lift(w)*u0).exquo(lift(q))
    rr=prem(v,Ph,5)[1]
    r0=prem(rr*adj,Ph,2)[1]
    return tm*u0-lift(q)*r0
 js=[W0.from_dict({i:K.convert(t)*z**i[0] for i,t in S.Poly(S.jacobi(j,1,1,2*X-1),X).terms()}) for j in (6,5,4)]
 Vs=[lift(j) for j in js]
 U=[uh(x*F) for F in Vs]
 E=[ev(F,l) for F in Vs]; G=[ev(u,l) for u in U]
 r6=E[1]*G[2]-E[2]*G[1];r5=E[2]*G[0]-E[0]*G[2];r4=E[0]*G[1]-E[1]*G[0]
 hh=x*(r6*Vs[0]+r5*Vs[1]+r4*Vs[2]);Ubar=r6*U[0]+r5*U[1]+r4*U[2]
 assert not ev(hh,l) and not ev(Ubar,l)
 Lt=(Ta.exquo(x-1)); tl=ev(Lt,l)
 eq=tl*(hh*tm+lift(w)*Ubar)+A(l)*lift(q)*Ph*Ubar
 eq=eq.exquo(x-A(l))
 Bpot=hh.exquo(x*(x-A(l)))
 q4=lift(q)*Ph
 Apot,rem=prem(eq,q4,6)
 assert not rem and Apot.degree()<=2
 def cancel(poly,g):
    return W.from_dict({i:v.exquo(g) for i,v in poly.items()})
 phl=ev(Ph,l)
 Bo=cancel(Bpot,k*k*d**5*phl)
 Ao=cancel(Apot,k*d**10*phl*dD)
 degk=lambda f:max(v.degree(k) for v in f.values())
 assert Bo.degree()==5 and Ao.degree()==2
 assert degk(Bo)<=1 and degk(Ao)<=2
 assert all(not v for (i,j),v in ev(Bo,A.one).items() if j==1)
 assert all(not v for (i,j),v in ev(Ao,A.one).items() if j==2)
 print('exact caps and common highest root',mid,degk(Bo),degk(Ao),1,flush=True)
 return K,Bo,Ao


from sympy.polys.agca.extensions import FiniteExtension
from itertools import combinations,permutations
from math import prod

AA,BB,CC=S.symbols('A B C')
rs=S.symbols('r:4')
ff,gg,sub=S.symmetrize(S.prod(AA+BB*(u+v)+CC*u*v for u,v in combinations(rs,2)),*rs,formal=True)
assert not gg
SEP=S.Poly(ff,AA,BB,CC,*[a for a,b in sub]).terms()
assert len(SEP)==71 and max(sum(e[3:]) for e,c in SEP)==3

def finite(K,Bo,Ao,p,z):
 X=S.symbols('X')
 iv=lambda x:pow(int(x)%p,-1,p)
 P=lambda v:S.Poly(v,X,modulus=p)
 h=iv(2);B=P(X*X*(X-1)**2)
 J=lambda f:P(sum(int(v)*iv(i+1)*X**(i+1) for (i,),v in f.terms()))
 F=P(z*X*D(z*X)); p1=B*P(X-h)
 assert F.degree()==6 and J(F).eval(1)
 n=(J(P(X)*p1)-int(J(P(X)*p1).eval(1))*iv(J(F).eval(1))*J(F)).exquo(B)
 C=6*n-P(X*X*(X-1))
 ls=[l for l in range(p) if C.eval(l)==0]
 assert C.degree()==3 and len(ls)==3
 def r(v):return int(v.numerator)*iv(v.denominator)%p
 def cv(v):
    if K==S.QQ:return r(v)
    t=0
    for u in v.to_list():t=(t*z+r(u))%p
    return t
 T,k=ring('k',S.GF(p)); E,x=ring('x',T)
 def mod(f,l):
    return E.from_dict({i:sum((cv(v)*pow(l,j,p)*k**e for (j,e),v in coeff.items()),T.zero)
                        for i,coeff in f.items()})
 def det_syl(f,g):
    n,m=f.degree(),g.degree();size=n+m
    U=[f.get((i,),T.zero) for i in range(n,-1,-1)]
    V=[g.get((i,),T.zero) for i in range(m,-1,-1)]
    C=[[T.zero]*i+U+[T.zero]*(m-i-1) for i in range(m)] + [[T.zero]*i+V+[T.zero]*(n-i-1) for i in range(n)]
    d=T.one;sgn=1
    for i in range(size-1):
        j=next((j for j in range(i,size) if C[j][i]),None)
        if j is None:return T.zero
        if j!=i:C[i],C[j]=C[j],C[i];sgn=-sgn
        e=C[i][i]
        for j in range(i+1,size):
            for t in range(i+1,size):
                C[j][t]=(e*C[j][t]-C[j][i]*C[i][t]).exquo(d)
            C[j][i]=T.zero
        d=e
    return sgn*C[-1][-1]
 result=[]
 for l in ls:
    BB=mod(Bo,l);AA=mod(Ao,l)
    assert BB.degree()==5 and AA.degree()==2
    cert=det_syl(BB,AA)
    assert cert.degree()==11 and cert.gcd(BB.LC).degree()==0
    ff=P(sum(int(v)*X**i for (i,),v in cert.items()))
    out=[]
    for fac,m in ff.factor_list()[1]:
       assert m==1 and fac.is_irreducible
       K2=FiniteExtension(fac.monic());assert K2.is_Field
       u=K2.generator; A,s=ring('s',K2); Q,Y=ring('Y',A)
       def evaluate(f):
          return A.from_dict({i:sum((K2.convert(int(w)%p)*u**j for (j,),w in v.items()),K2.zero)
                              for i,v in f.items()})
       Bp,Ap=evaluate(BB),evaluate(AA)
       assert Bp.degree()==5
       def div(f,g):
          q=A.zero;r=f
          while r and r.degree()>=g.degree():
             v=A(r.LC/g.LC)*s**(r.degree()-g.degree());q+=v;r-=v*g
          return q,r
       def gcd(f,g):
          while g:f,g=g,div(f,g)[1]
          return f*A(f.LC.inverse()) if f else f
       H=gcd(Bp,Ap)
       if H.degree()==0:
          out.append((fac.degree(),0,0))
          continue
       def red(f):return div(f,H)[1]
       a=1-z*s
       By=sum((Q(A(v))*((1-Y)*iv(z))**i for (i,),v in Bp.items()),Q.zero)
       Ds=D(Y).exquo(Y-(1-z))
       Drel=Ds(a)+a*Ds.diff(Y)(a)
       N0=red(-30*By.get((0,),A.zero)*Drel)
       Na=red(-30*a*Ds.get((0,),A.zero)*By.diff(Y)(a))
       cont=[By.LC]
       for j in range(4,0,-1):cont.append(red(By.get((j,),A.zero)+a*cont[-1]))
       cont.reverse();assert not red(By.get((0,),A.zero)+a*cont[0])
       q0,q1,q2,q3,q4=cont
       inputs=(red(a*a*N0),red(-a*N0),red(N0+Na),-q3,q2,-q1,q0)
       norm=A.zero
       for ex,w in SEP:
          u0=A(int(w))
          for v,j in zip(inputs,ex):
             for _ in range(j):u0=red(u0*v)
          for _ in range(3-sum(ex[3:])):u0=red(u0*q4)
          norm+=u0
       ng=gcd(H,norm).degree()
       assert ng==0
       out.append((fac.degree(),H.degree(),ng))
    result.append((l,out))
 return result

def main():
 for mid,p,z in [(True,113,57),(False,61,7)]:
    assert D(z)%p==0 and (z==pow(2,-1,p))==mid
    K,Bo,Ao=exact(mid)
    out=finite(K,Bo,Ao,p,z)
    assert len(out)==3
    print("reverse ordinary pole/inlet",p,z,out,flush=True)

if __name__=='__main__':
 main()
