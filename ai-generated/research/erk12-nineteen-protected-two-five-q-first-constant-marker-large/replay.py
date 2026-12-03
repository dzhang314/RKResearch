#!/usr/bin/env python3
"""Full exact residual factor tests for the constant original q-first marker."""
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
import sys
import flint
import sympy as s

def load_projection():
    p=Path(__file__).resolve().parent.parent/(
        "erk12-nineteen-protected-two-five-q-first-constant-marker-projection/replay.py"
    )
    spec=spec_from_file_location("protected_constant_q_projection",p)
    assert spec is not None and spec.loader is not None
    m=module_from_spec(spec)
    old=sys.dont_write_bytecode
    try:
        sys.dont_write_bytecode=True
        spec.loader.exec_module(m)
    finally:
        sys.dont_write_bytecode=old
    return m

f=load_projection()
z,r,t,x=f.z,f.r,f.t,f.x
f1,f2,M20,R3=f.f1,f.f2,f.M20,f.R3
fp,prim=f.fp,f.prim
a2,Zq,D5=f.a2,f.Zq,f.D5
subs=s.subresultants(f1,f2,t)
S1=subs[-2]
H1=s.cancel(S1/(r*r*z**3*(z-r)**4))
assert s.fraction(H1)[1]==1
H1=s.Poly(H1,z,r,t).primitive()[1].as_expr()
H2=prim(R3.resultant(fp(H1),'t'))
assert (s.degree(H1,z),s.degree(H1,r),s.degree(H1,t))==(21,14,1)
assert H2.degrees()==(244,158,0,0)
mp=fp(M20).to_dict(); hp=H2.to_dict()
def g131(G,p):
 m=flint.nmod_poly(list(map(int,G.coeffs())),p)
 if m.degree()!=131:return ('G leader',)
 _,ff0=m.factor()
 if any(m!=1 for g,m in ff0):return ('squarefree',)
 out=[]
 for g,_ in ff0:
  F=flint.fq_default_ctx(modulus=flint.fmpz_mod_poly_ctx(p)(list(map(int,g.coeffs()))),var='z',fq_type='FQ_NMOD',check_modulus=False)
  C=flint.fq_default_poly_ctx(F)
  zz=[F.one()]
  z0=F.gen()
  for j in range(H2.degrees()[0]):zz.append(zz[-1]*z0)
  def proj(P,d):
   ret=[F.zero()]*(d+1)
   for (i,j,_,_),a in P.items():
    aa=int(a)%p
    if aa:ret[j]+=F(aa)*zz[i]
   return C(ret)
  a,b=proj(mp,20),proj(hp,H2.degrees()[1])
  if (a.degree(),b.degree())!=(20,H2.degrees()[1]):
   return ('leaders',g.degree(),a.degree(),b.degree())
  out.append((g.degree(),a.gcd(b).degree()))
 return sorted(out)

def tail_receipt(big,G,prime):
    gp=flint.nmod_poly(list(map(int,G.coeffs())),prime)
    assert gp.degree()==G.degree()
    _,factors=gp.factor()
    assert all(m==1 for _,m in factors)
    terms={k:v.to_dict() for k,v in {
        "F1":fp(f1),"F2":fp(f2),"A2":fp(a2),
        "Zq":fp(Zq),"R3":R3,"Umain":big,
    }.items()}
    out=[]
    for g,_ in factors:
        KF=flint.fq_default_ctx(
            modulus=flint.fmpz_mod_poly_ctx(prime)(list(map(int,g.coeffs()))),
            var="Z",fq_type="FQ_NMOD",check_modulus=False,
        )
        CC=flint.fq_default_poly_ctx(KF)
        Z=KF.gen()
        X=CC([KF.zero(),KF.one()])
        cv=lambda j:KF(int(j)%prime)

        def powers(a,n):
            ps=[KF.one()]
            for j in range(n):ps.append(ps[-1]*a)
            return ps

        zz=powers(Z,149)

        def proj(key,ind,R=KF.zero(),T=KF.zero()):
            p=terms[key]
            rr=powers(R,max(m[1] for m in p))
            tt=powers(T,max(m[2] for m in p))
            cs=[KF.zero()]*(max(m[ind] for m in p)+1)
            for m,c in p.items():
                a=int(c)%prime
                if a==0:continue
                v=cv(a)*zz[m[0]]
                if ind!=1:v*=rr[m[1]]
                if ind!=2:v*=tt[m[2]]
                cs[m[ind]]+=v
            return CC(cs)

        u,v=proj("F1",2),proj("Umain",2)
        assert u.degree()==5, ('t leader',g.degree(),u.degree())
        tu=u.gcd(v)
        if tu.degree()==0:
            out.append((g.degree(),'t gcd 0'));continue
        assert tu.degree()==1, ('t gcd',g.degree(),tu.degree())
        T=-tu[0]/tu[1]
        u,v=proj("F2",1,T=T),proj("R3",1,T=T)
        assert u.degree()==5, ('r leader',g.degree(),u.degree())
        rr=u.gcd(v)
        if rr.degree()==0:
            out.append((g.degree(),'r gcd 0'));continue
        assert rr.degree()==1, ('r gcd',g.degree(),rr.degree())
        R=-rr[0]/rr[1]
        a,b=proj("A2",3,R,T),proj("Zq",3,R,T)
        assert a.degree()==2 and b.degree()==3, ('x leader',g.degree(),a.degree(),b.degree())
        xc=a.gcd(b)
        if xc.degree()==0:
            out.append((g.degree(),'x gcd 0'));continue
        assert xc.degree()==1, ('x gcd',g.degree(),xc.degree())
        X0=-xc[0]/xc[1]
        P=3*Z*Z-15*Z+20
        assert all(not a.is_zero() for a in (
            P,Z,Z-1,Z-2,R,R-1,R-2,R-Z,X0,X0-2,X0-Z,X0-R,T,
        )), ('clock guards',g.degree())

        def S5(y):return -(y*(Z-2)**2+Z*Z-7*Z+12)/P
        def D(y):return S5(y)+(3+Z+R)/cv(5)
        def K(y):return y*(y-2)*(y-Z)
        def Er(y):return (y-1)*K(y)
        def E(y):return (y-R)*Er(y)
        def Br(y):return y**5/cv(5)-(3+Z)*y**4/cv(4)+(2+3*Z)*y**3/cv(3)-Z*y*y
        def B1(y):return y**6/cv(6)-(3+Z)*y**5/cv(5)+(2+3*Z)*y**4/cv(4)-2*Z*y**3/cv(3)
        def Bs(y):return B1(y)+(5*S5(y)+3+Z)*Br(y)
        assert not D(R).is_zero(), ('D(r)',g.degree())
        scale=D5(2*T)
        assert not scale.is_zero(), ('scale',g.degree())
        Mr=-Bs(R)/D(R)
        assert not Mr.is_zero(), ('M(r)',g.degree())
        Cstar=K(R)**2/(2*Mr)
        V=R+R*(R-1)*(2*Z+1-3*R-5*Cstar)
        assert not V.is_zero()
        tau=V*(R-2)*(R-Z)/Mr
        pivot=2*(Cstar-(X0-R)*tau)
        assert not pivot.is_zero(), ('M(x) pivot',g.degree())
        Mx=K(X0)**2/pivot
        Wx=Mx+5*Br(X0)
        rrval=X0*D5(T*X0)+cv(3)*Wx*scale/cv(2)
        if not rrval.is_zero():
            out.append((g.degree(),'third marker',int(rrval.norm())));continue
        assert not E(X0).is_zero(), ('E(x)',g.degree())

        def Ps(y):return -K(y)*(3*y*y-2*(Z+2)*y+2*Z)-5*Cstar*Er(y)
        delta=(Ps(X0)-tau*(Mx-5*E(X0)))/E(X0)
        def psi(y):return Cstar-(y-R)*tau-delta*D(y)

        wd=3*scale
        wn=-2*X*D5(T*X)
        mn=wn-5*Br(X)*wd
        poly_y=psi(X)*mn-(K(X)**2/cv(2)+delta*Bs(X))*wd
        Y2,ry=divmod(poly_y,X*(X-2)*(X-Z)*(X-R)*(X-X0))
        assert ry.is_zero() and Y2.degree()==2, ('y leader/rem',g.degree(),Y2.degree(),ry.degree())

        def JF(y):return 132*y**7/cv(7)-55*y**6+60*y**5-30*y**4+cv(20)*y**3/cv(3)-y*y/cv(2)
        Wr=Mr+5*Br(R)
        Wx=Mx+5*Br(X0)
        W2=-cv(4)/cv(3)
        Wz=-Z**3*P/cv(12)
        Gr=Mr
        Gx=Mx+5*(X0-R)*Mx*Er(R)/Mr
        reads=[(cv(2),W2,KF.zero()),(Z,Wz,KF.zero()),(R,Wr,Gr),(X0,Wx,Gx)]
        rows=[[w,y*w,y*y*w,JF(T*y),h] for y,w,h in reads]

        def det(mat):
            a=[list(row) for row in mat]
            acc=KF.one()
            for j in range(len(a)):
                k=next((k for k in range(j,len(a)) if not a[k][j].is_zero()),None)
                if k is None:return KF.zero()
                if k!=j:
                    a[k],a[j]=a[j],a[k]
                    acc=-acc
                z=a[j][j]
                acc*=z
                for i in range(j+1,len(a)):
                    c=a[i][j]/z
                    for l in range(j+1,len(a)):a[i][l]-=c*a[j][l]
            return acc

        cof=[det([o[:j]+o[j+1:] for o in rows])*(-1 if j%2 else 1)
             for j in range(5)]
        kx=(D(X)*mn+Bs(X)*wd)/E(X0)
        kr=((X-R)*mn-kx*(Mx-5*E(X0)))/Mr
        Gn=mn+5*(kx*Er(X0)+kr*Er(R))
        last=[wn,X*wn,X*X*wn,JF(T*X)*wd,Gn]
        G7=sum((c*v for c,v in zip(cof,last)),CC([]))
        assert Y2.gcd(G7).degree()==0, ('y gcd',g.degree(),Y2.gcd(G7).degree())
        out.append((g.degree(),'f7',G7.degree()))
    return sorted(out)


if __name__=="__main__":
    big,factors=f.direct()
    tab131=[(3,0),(17,0),(21,0),(90,0)]
    out=g131(factors[131],13)
    assert out==tab131
    print(131,13,out,flush=True)
    wanted={
      (150,13):[(3,9),(6,9),(7,1),(17,9),(24,1),(28,8),(65,11)],
      (150,19):[(2,7),(13,5),(14,13),(52,14),(69,2)],
      (566,23):[7,9,11,15,39,42,71,95,277],
      (566,47):[4,5,8,9,44,85,411],
    }
    for (j,p),values in wanted.items():
        out=tail_receipt(big,factors[j],p)
        target=[(d,"third marker",n) for d,n in values] if j==150 else [(d,"f7",8) for d in values]
        assert out==target
        print(j,p,out,flush=True)
