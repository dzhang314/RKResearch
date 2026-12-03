#!/usr/bin/env python3
"""The literal grade-seven obstruction on the full degree-599 factor."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import flint


def load_direct():
    p=Path(__file__).resolve().parent.parent/(
        "erk12-nineteen-protected-two-five-nonfixed-pole-q-first-direct-projection/replay.py"
    )
    spec=spec_from_file_location("erk12_qfirst_direct",p)
    assert spec is not None and spec.loader is not None
    m=module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


d=load_direct()
f=d.finite


def run(big,G):
    prime=61
    gp=flint.nmod_poly(list(map(int,G.coeffs())),prime)
    assert gp.degree()==599
    _,factors=gp.factor()
    assert all(m==1 for _,m in factors)
    terms={k:v.to_dict() for k,v in {
        "F1":f.fp(f.f1),"F2":f.fp(f.f2),"A2":f.fp(f.a2),
        "Zq":f.fp(f.Zq),"R3":f.R3,"Umain":big,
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
        assert u.degree()==5
        tu=u.gcd(v)
        assert tu.degree()==1
        T=-tu[0]/tu[1]
        u,v=proj("F2",1,T=T),proj("R3",1,T=T)
        assert u.degree()==5
        rr=u.gcd(v)
        assert rr.degree()==1
        R=-rr[0]/rr[1]
        a,b=proj("A2",3,R,T),proj("Zq",3,R,T)
        assert a.degree()==2 and b.degree()==3
        xc=a.gcd(b)
        assert xc.degree()==1
        X0=-xc[0]/xc[1]
        P=3*Z*Z-15*Z+20
        assert all(not a.is_zero() for a in (
            P,Z,Z-1,Z-2,R,R-1,R-2,R-Z,X0,X0-1,X0-2,X0-Z,X0-R,T,
        ))

        def S5(y):return -(y*(Z-2)**2+Z*Z-7*Z+12)/P
        def D(y):return S5(y)+(3+Z+R)/cv(5)
        def K(y):return y*(y-2)*(y-Z)
        def Er(y):return (y-1)*K(y)
        def E(y):return (y-R)*Er(y)
        def Br(y):return y**5/cv(5)-(3+Z)*y**4/cv(4)+(2+3*Z)*y**3/cv(3)-Z*y*y
        def B1(y):return y**6/cv(6)-(3+Z)*y**5/cv(5)+(2+3*Z)*y**4/cv(4)-2*Z*y**3/cv(3)
        def Bs(y):return B1(y)+(5*S5(y)+3+Z)*Br(y)
        assert all(not D(y).is_zero() for y in (KF.zero(),KF.one(),cv(2),Z,R,X0))
        scale=f.D5(2*T)
        assert not scale.is_zero() and not f.D5(T).is_zero()
        Mr=-Bs(R)/D(R)
        Mx=-Bs(X0)/D(X0)
        assert all(not a.is_zero() for a in (Mr,Mx,E(X0)))
        Cstar=K(R)**2/(2*Mr)
        V=R+R*(R-1)*(2*Z+1-3*R-5*Cstar)
        assert not V.is_zero()
        tau=V*(R-2)*(R-Z)/Mr

        def Ps(y):return -K(y)*(3*y*y-2*(Z+2)*y+2*Z)-5*Cstar*Er(y)
        delta=(Ps(X0)-tau*(Mx-5*E(X0)))/E(X0)
        def psi(y):return Cstar-(y-R)*tau-delta*D(y)

        assert not psi(KF.one()).is_zero()
        wd=3*(X-1)*scale
        wn=-2*X*f.D5(T*X)
        mn=wn-5*Br(X)*wd
        poly_y=psi(X)*mn-(K(X)**2/cv(2)+delta*Bs(X))*wd
        Y2,ry=divmod(poly_y,X*(X-2)*(X-Z)*(X-R)*(X-X0))
        assert ry.is_zero() and Y2.degree()==2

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
        assert Y2.gcd(G7).degree()==0
        out.append(g.degree())
    assert sorted(out)==[1,2,3,11,13,16,26,55,472]
    print("G599, prime 61, true quadratic/grade-seven gcd 0 in all factors",sorted(out))


if __name__=="__main__":
    big,_,facts=d.direct()
    run(big,facts[599])
