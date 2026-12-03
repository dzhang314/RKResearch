#!/usr/bin/env python3
"""Original intermediate direct-projection fibres, not nominal-clock reconstructions."""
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
pks={k:f.fp(v).to_dict() for k,v in
     dict(F1=f.f1,F2=f.f2,A2=f.a2,Zq=f.Zq,M20=f.M20).items()}
pks["H2"]=f.H2.to_dict()


def receipt(G,prime,which):
    ff=flint.nmod_poly(list(map(int,G.coeffs())),prime)
    assert ff.degree()==which
    _,factors=ff.factor()
    assert all(m==1 for _,m in factors)
    assert sum(g.degree() for g,m in factors)==which
    rows=[]
    for g,_ in factors:
        K=flint.fq_default_ctx(
            modulus=flint.fmpz_mod_poly_ctx(prime)(list(map(int,g.coeffs()))),
            var="Z",fq_type="FQ_NMOD",check_modulus=False,
        )
        C=flint.fq_default_poly_ctx(K)
        Z=K.gen()
        cv=lambda j:K(int(j)%prime)

        def powers(a,n):
            v=[K.one()]
            for j in range(n):v.append(v[-1]*a)
            return v

        zz=powers(Z,max(m[0] for p in pks.values() for m in p))

        def obs(key,i,R=K.zero(),T=K.zero()):
            p=pks[key]
            ret=[K.zero()]*(max(m[i] for m in p)+1)
            rr=powers(R,max(m[1] for m in p))
            tt=powers(T,max(m[2] for m in p))
            for m,c0 in p.items():
                c=int(c0)%prime
                if c==0:continue
                a=cv(c)*zz[m[0]]
                if i!=1:a*=rr[m[1]]
                if i!=2:a*=tt[m[2]]
                ret[m[i]]+=a
            return C(ret)

        a,b=obs("M20",1),obs("H2",1)
        assert a.degree()==20 and b.degree()==158
        h=a.gcd(b)
        if which==133:
            assert h.degree()==0
            rows.append((g.degree(),0))
            continue
        assert h.degree()==1
        R=-h[0]/h[1]
        a,b=obs("F1",2,R),obs("F2",2,R)
        assert a.degree()==b.degree()==5
        h=a.gcd(b)
        assert h.degree()==1
        T=-h[0]/h[1]
        a,b=obs("A2",3,R,T),obs("Zq",3,R,T)
        assert a.degree()==2 and b.degree()==3
        h=a.gcd(b)
        assert h.degree()==1
        X=-h[0]/h[1]
        P=3*Z*Z-15*Z+20
        assert all(not a.is_zero() for a in
                   (P,Z,Z-2,R,R-1,R-2,R-Z,X,X-1,X-2,X-Z,X-R,T))
        def S5(v):return -(v*(Z-2)**2+Z*Z-7*Z+12)/P
        def D(v):return (R+5*S5(v)+3+Z)/cv(5)
        def Kv(v):return v*(v-2)*(v-Z)
        def Br(v):
            return v**5/cv(5)-(3+Z)*v**4/cv(4)+(2+3*Z)*v**3/cv(3)-Z*v*v
        def B1(v):
            return v**6/cv(6)-(3+Z)*v**5/cv(5)+(2+3*Z)*v**4/cv(4)-2*Z*v**3/cv(3)
        def Bs(v):return B1(v)+(5*S5(v)+3+Z)*Br(v)
        assert D(X).is_zero() and not D(R).is_zero()
        Mr=-Bs(R)/D(R)
        assert not Mr.is_zero()
        Cs=Kv(R)**2/(2*Mr)
        V=R+R*(R-1)*(2*Z+1-3*R-5*Cs)
        tau=V*(R-2)*(R-Z)/Mr
        wh=2*(Cs-(X-R)*tau)
        assert not wh.is_zero()
        Wx=Kv(X)**2/wh+5*Br(X)
        val=X*f.D5(X*T)+cv(3)*(X-1)*Wx*f.D5(2*T)/cv(2)
        assert not val.is_zero()
        rows.append((g.degree(),int(val.norm())))
    return sorted(rows)


def run(facts):
    expected={
        (133,31):[(1,0),(1,0),(3,0),(18,0),(39,0),(71,0)],
        (133,41):[(4,0),(14,0),(27,0),(37,0),(51,0)],
        (155,31):[(2,6),(4,2),(5,18),(6,13),(66,26),(72,29)],
        (155,37):[(2,20),(8,25),(21,29),(42,14),(82,27)],
    }
    for (which,prime),table in expected.items():
        got=receipt(facts[which],prime,which)
        assert got==table
        print(which,prime,got)


if __name__=="__main__":
    _,_,facts=d.direct()
    run(facts)
