"""Independent FLINT factorization and extension-polynomial check, with literal zero tests."""
from flint import (nmod_poly as P, nmod_mat as M, fq_default_ctx as FC,
                   fq_default_poly_ctx as PC, fmpz_mod_poly_ctx as MC)
from itertools import permutations, combinations
from collections import Counter

D=[1,-27,225,-825,1485,-1287,429]
H=[0,14,-336,2520,-8400,13860,-11088,3432]
ROOTS={
    1237:[184,435,507,731,803,1054],
    1361:[228,425,610,752,937,1134],
    202751:[8122,39185,86172,116580,163567,194630],
    202987:[9318,19286,22445,180543,183702,193670],
}
NONPROOF_PLACES={
    1237:[(731,435,'late root is a fixed omitted root'),(803,1054,'zero strict-prefix coefficient')],
    1361:[(937,610,'zero strict-prefix coefficient')],
    202751:[],202987:[],
}

def det_pol(rows):
    if len(rows)==1:return rows[0][0]
    return sum((-1)**j*v*det_pol([a[:j]+a[j+1:] for a in rows[1:]])
               for j,v in enumerate(rows[0]))

def ext(p,q):
    if q.degree()==1:
        C=FC(p,1)
        return C,C(int(-q[0]/q[1]))
    C=FC(modulus=MC(p)(list(map(int,q.coeffs()))))
    return C,C.gen()

for p,rr in ROOTS.items():
    dp=P(D,p); hp=P(H,p); x=P([0,1],p)
    assert dp.derivative().gcd(dp).degree()==0
    assert sorted(int(-q[0]/q[1]) for q,m in dp.factor()[1] if m==1 and q.degree()==1)==rr
    G=x*dp; Gf=(x-1)*dp; Gl=x*Gf
    counts=Counter(); bad=[]
    for th,A in permutations(rr,2):
        def dmat(a):
            return int(M([list(map(int,q)) for q in a],p).det())
        def qdiv(g,k):
            v,e=divmod(g,k)
            assert e.is_zero()
            return v
        def zeta(g,r,a,b=0):
            k=qdiv(g,x-r)
            assert k(r)!=0
            j=k.integral()
            return (j(a)-j(b))/k(r)
        h=x*(x-th)*(x-A)
        P0=qdiv(dp,(x-th)*(x-A));pb=P0*pow(429,-1,p)
        om=[a for a in rr if a not in (th,A)]
        za=[zeta(G,w,A) for w in om]; zt=[zeta(G,w,th) for w in om]
        assert all(v!=0 for v in [hp(A),hp(th)]+za)
        rat=hp(th)/hp(A)
        c=[t-rat*a for a,t in zip(za,zt)]
        rc=[w*y for w,y in zip(om,c)]
        der=[pb.derivative()(w) for w in om]
        ls=[qdiv(pb,x-w)/u for w,u in zip(om,der)]
        U=sum(q/(a*d) for q,a,d in zip(ls,za,der))
        assert U(th)!=0
        K4=pb-U*(pb(th)/U(th))
        assert K4(th)==0 and K4(0)!=0 and K4(A)!=0
        K4om=[K4(w) for w in om]
        for xi in (0,A):
            rows=[]
            for row in (zt,rc):
                val=[q*k*(w-xi) for q,k,w in zip(row,K4om,om)]
                rows.append([sum(val),sum(a*w for a,w in zip(val,om))])
            assert dmat(rows)!=0,(p,th,A,xi,'four-one')
        vals=[a*b*w*(w-A) for a,b,w in zip(c,K4om,om)]
        den=sum(vals)
        assert den!=0
        z=sum(v*w for v,w in zip(vals,om))/den
        K=K4*x*(x-A)*(x-z)
        J=K.integral()
        J=J-hp*(J(th)/hp(th))
        assert any(dmat([[K(w),w*K(w),J(w)] for w in rows])!=0
                   for rows in combinations(om,3)),(p,th,A,'four-two')
        counts['four-before']+=1

        # Extract all roots of the late-sixth quadratic in simple finite extensions.
        def fd(z):
            return dmat((za,[w*a for w,a in zip(om,za)],
                         [(w-z)*b for w,b in zip(om,zt)],
                         [(w-z)*b for w,b in zip(om,rc)]))
        d0,d1,dm=fd(0),fd(1),fd(-1)
        L=P([d0,(d1-dm)*pow(2,-1,p)%p,(d1+dm-2*d0)*pow(2,-1,p)%p],p)
        assert L.degree()==2 and L.gcd(L.derivative()).degree()==0
        rows=[[int(x) for x in row] for row in (zt,za,rc)]
        cof=[(-1)**i*dmat([row[:i]+row[i+1:] for row in rows])%p for i in range(4)]
        assert all(v!=0 for v in cof)
        U=sum(q*v for q,v in zip(ls,cof))
        for xi in (0,A):
            b0=U(th)/pb(th); b1=U(xi)/pb(xi)
            s=(b1-b0)/(xi-th)
            T=qdiv(U-pb*(s*(x-th)+b0),(x-th)*(x-xi))
            for q,m in L.factor()[1]:
                assert m==1
                C,z=ext(p,q)
                fp=PC(C); y=fp.gen()
                to=lambda g:fp(list(map(int,g.coeffs())))
                F=to(T);bar=to(pb); pp=to(P0)
                assert not F(z).is_zero()
                Q=bar-bar(z)/F(z)*F
                lin=y-C(A if xi==0 else 0)
                g,inv,_=lin.xgcd(Q)
                assert g==fp([1])
                src=to(h)*(pp*inv%Q)
                J=fp([C(0)]+[w/C(i+1) for i,w in enumerate(src.coeffs())])
                assert J(C(th)).is_zero() and J(C(A)).is_zero()
                g,inv,_=pp.xgcd(Q)
                assert g==fp([1]),(p,th,A,xi,'P0 in quartic')
                remainder=J*inv%Q
                assert not remainder(C(th)).is_zero() and not remainder(C(xi)).is_zero(),(p,th,A,xi)
                counts['quartic extension degree sum']+=q.degree()

        # Construct the observability polynomial independently using FLINT polynomials.
        Ubas=[q/h(w) for q,w in zip(ls,om)]
        Jbas=[(h*u).integral() for u in Ubas]
        V=[[j(w)-hp(w)*j(th)/hp(th) for j in Jbas] for w in om]
        T=[[P([int(V[a][b])],p)-(om[a]*x if a==b else 0)
            for b in range(4)] for a in range(4)]
        Rows=[[P([int(v)],p) for v in c]]
        for _ in range(3):
            Rows.append([sum(Rows[-1][j]*T[j][i] for j in range(4)) for i in range(4)])
        O=det_pol(Rows)
        assert O.degree()==6 and O.gcd(O.derivative()).degree()==0
        W=[(-1)**i*det_pol([a[:i]+a[i+1:] for a in Rows[:3]]) for i in range(4)]
        F=[(w-th)*zeta(Gf,w,1,A)/(zeta(Gl,w,1)*d) for w,d in zip(om,der)]
        for q,m in O.factor()[1]:
            assert m==1
            C,s=ext(p,q)
            fp=PC(C); y=fp.gen()
            to=lambda g:fp(list(map(int,g.coeffs())))
            co=[to(w)(s) for w in W]
            assert all(not w.is_zero() for w in co)
            ws=[C(int(a))/w for a,w in zip(F,co)]
            den=sum(ws,C(0))
            assert not den.is_zero()
            z=sum((C(v)*u for v,u in zip(om,ws)),C(0))/den
            assert z not in (C(0),C(th),C(A))
            bar=to(pb);pp=to(P0)
            if bar(z).is_zero():
                bad.append((th,A,'late root is a fixed omitted root'))
                continue
            U=sum((to(v)*w for v,w in zip(Ubas,co)),fp([]))
            assert not U(z).is_zero()
            Q=bar-bar(z)/U(z)*U
            R3,rem=divmod(Q,y-z); assert rem.is_zero() and R3.degree()==3
            F4=(y-C(A))*R3
            source=y*(y-C(th))*(pp-C(429)*F4)
            assert source.degree()<=5
            J=fp([C(0)]+[w/C(i+1) for i,w in enumerate(source.coeffs())])
            g,inv,_=pp.xgcd(F4)
            assert g==fp([1]),(p,th,A,'P0 in strict-prefix quartic')
            if (J*inv%F4)(C(0)).is_zero():
                bad.append((th,A,'zero strict-prefix coefficient'))
            counts['six-observability extension degree sum']+=q.degree()
    assert bad==NONPROOF_PLACES[p],(p,bad)
    assert counts['four-before']==30 and counts['quartic extension degree sum']==120
    if p!=1237:assert counts['six-observability extension degree sum']==180
    print(p,dict(counts),"nonproof-place collisions:",bad)
print("Independent FLINT factor-by-factor checks use explicit element and polynomial zero predicates.")
