#!/usr/bin/env python3
"""Independent integer/Bareiss and monic-algebra checks of the six-clock exits."""
from itertools import permutations, combinations
from math import comb, isqrt, prod
from algebra import (Prime, Monic, lin, conv, integer_J, det_int, det_mod, tr,
                     coeff, div_z, rs, ev, horner_quot, pa, ps, pm, polydet)

D=[1,-27,225,-825,1485,-1287,429]
H=[0,14,-336,2520,-8400,13860,-11088,3432]
DEN=840
PRIMES=(1237,1361,202751,202987)

def legendre(n):
    return [(-1)**(n+k)*comb(n,k)*comb(n+k,k) for k in range(n+1)]
assert [56*c for c in D]==[k*legendre(7)[k] for k in range(1,8)]
assert H==[a+b for a,b in zip(legendre(6)+[0],legendre(7))]
G=[0]+D; GF=conv([-1,1],D); GL=[0]+GF
def integ(R,f):
    return [R.zero]+[R.mul(R.cn(pow(i+1,-1,R.p)),a) for i,a in enumerate(f)]
def local_div(f,x,p):
    q,r=div_z(f,x)
    assert r%p==0
    return [z%p for z in q]
def deriv(f):return [i*a for i,a in enumerate(f)][1:]
def xsub(f,x):return [f.cn(-x),f.one]
def signed_cofs(f,M):
    return [ps(f,polydet(f,[r[:j]+r[j+1:] for r in M]),f.cn((-1)**j)) for j in range(4)]

for p in PRIMES:
    assert all(p%i for i in range(2,isqrt(p)+1)) and DEN%p and 429%p
    f=Prime(p)
    roots=[x for x in range(p) if not lin(D,x)%p]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    counts={};products={};bad=[]
    def guard(name,value):
        v=value%p
        assert v,(p,theta,A,name)
        counts[name]=counts.get(name,0)+1
        products[name]=products.get(name,1)*v%p
    def dm(M):
        a=det_mod(M,p)
        assert a==det_int(M)%p
        return a
    def jp(g,y):
        v=ev(f,integ(f,g),y)
        assert v==integer_J(g,y)*pow(DEN,-1,p)%p
        return v
    def card(G,r,end,start=0):
        q=local_div(G,r,p);der=lin(q,r)%p
        assert der
        return (jp(q,end)-jp(q,start))*pow(der,-1,p)%p
    def interp(g,vals,bases):
        return [rs(g,(g.mul(v,g.cn(coeff(row,i))) for row,v in zip(bases,vals))) for i in range(4)]
    for theta,A in permutations(roots,2):
        Omit=[r for r in roots if r not in (theta,A)]
        HA,HT=lin(H,A)%p,lin(H,theta)%p
        assert HA and HT
        r=HT*pow(HA,-1,p)%p
        ZA=[card(G,i,A) for i in Omit]; ZT=[card(G,i,theta) for i in Omit]
        c=[(u-r*v)%p for u,v in zip(ZT,ZA)]
        rc=[(u*v)%p for u,v in zip(Omit,c)]
        rZA=[(u*v)%p for u,v in zip(Omit,ZA)]
        P0=local_div(local_div(D,theta,p),A,p)
        pb=ps(f,P0,pow(429,-1,p))
        h=pm(f,pm(f,[0,1],xsub(f,theta)),xsub(f,A))
        Card=[];Ubas=[];der=[];F=[]
        for u in Omit:
            q=local_div(pb,u,p);d=lin(q,u)%p;hh=lin(h,u)%p
            assert d and hh
            der.append(d)
            cc=ps(f,q,pow(d,-1,p))
            Card.append(cc)
            Ubas.append(ps(f,cc,pow(hh,-1,p)))
            ff=card(GF,u,1,A);ll=card(GL,u,1)
            assert ff and ll
            F.append((u-theta)*ff*pow(ll*d%p,-1,p)%p)
        for v in (theta,A,0):assert ev(f,pb,v)
        # Four actual earlier head labels, with K4 fixed by the theta root.
        U=interp(f,[pow(a*d%p,-1,p) for a,d in zip(ZA,der)],Card)
        u=ev(f,U,theta)
        guard("K4_pivot",u)
        K4=pa(f,pb,ps(f,U,-ev(f,pb,theta)*pow(u,-1,p)%p))
        assert ev(f,K4,theta)==0 and len(K4)==5 and K4[-1]==1
        for xi in (0,A):guard("K4_no_extra",ev(f,K4,xi))
        ku=[ev(f,K4,j) for j in Omit]
        assert all(ku)
        for xi in (0,A):
            rows=[]
            for t in (ZT,rc):
                a=[v*u*(j-xi) for v,u,j in zip(t,ku,Omit)]
                rows.append([sum(a),sum(v*j for v,j in zip(a,Omit))])
            guard("four_one_extra",dm(rows))
        v=[u*k*j*(j-A) for j,u,k in zip(Omit,c,ku)]
        dv=sum(v)%p
        guard("four_two_late_pivot",dv)
        z=sum(a*j for a,j in zip(v,Omit))*pow(dv,-1,p)%p
        K=pm(f,K4,pm(f,[0,1],pm(f,xsub(f,A),xsub(f,z))))
        eta=-jp(K,theta)*pow(HT,-1,p)%p
        mrows=[[ev(f,K,j),j*ev(f,K,j),jp(K,j)+eta*lin(H,j)] for j in Omit]
        guard("four_both_extra",next((a for rows in combinations(mrows,3) if (a:=dm(rows))),0))
        # Five earlier and one extra: exact later quadratic, nested monic quartic,
        # and the head coefficient evaluated at the two additional actual heads.
        B=[]
        for row in (ZA,rZA):
            B.append([[v] for v in row])
        for row in (ZT,rc):
            B.append([[v*j%p,-v%p] for v,j in zip(row,Omit)])
        L=polydet(f,B)
        assert len(L)==3
        guard("late_quad_degree",L[-1])
        C=Monic(f,ps(f,L,pow(L[-1],-1,p)))
        guard("late_quad_simple",C.norm(ev(C,list(map(C.cn,deriv(L))),C.x)))
        for j in (0,theta,A):guard("late_quad_no_special",ev(f,L,j))
        cofs=[(-1)**i*dm([row[:i]+row[i+1:] for row in (ZT,ZA,rc)])%p for i in range(4)]
        for v in cofs:guard("pencil_cofactor",v)
        U=interp(f,cofs,Card)
        for xi in (0,A):
            v=ev(f,U,theta)*pow(ev(f,pb,theta),-1,p)%p
            w=ev(f,U,xi)*pow(ev(f,pb,xi),-1,p)%p
            a=(w-v)*pow((xi-theta)%p,-1,p)%p
            T=local_div(local_div(pa(f,U,ps(f,pm(f,pb,[(v-a*theta)%p,a]),p-1)),theta,p),xi,p)
            assert len(T)<=4
            tc=list(map(C.cn,T));pbc=list(map(C.cn,pb))
            dc=ev(C,tc,C.x)
            guard("quartic_lambda_pivot",C.norm(dc))
            lam=C.neg(C.mul(ev(C,pbc,C.x),C.inv(dc)))
            Q=pa(C,pbc,ps(C,tc,lam))
            assert len(Q)==5 and Q[-1]==C.one
            E=Monic(C,Q);divisor=E.sub(E.x,E.cn(A if xi==0 else 0))
            guard("matched_quartic_inverse",E.norm(divisor))
            Tnew=E.mul(ev(E,list(map(E.cn,P0)),E.x),E.inv(divisor))
            source=pm(C,list(map(C.cn,h)),Tnew)
            assert len(source)<=7
            J=integ(C,source)
            assert ev(C,J,C.cn(theta))==C.zero and ev(C,J,C.cn(A))==C.zero
            P0q=ev(E,list(map(E.cn,P0)),E.x)
            guard("head_fold_P0_unit",E.norm(P0q))
            R=E.mul(ev(E,list(map(E.emb,J)),E.x),E.inv(P0q))
            guard("head_remainder_at_theta",C.norm(ev(C,R,C.cn(theta))))
            guard("head_remainder_at_xi",C.norm(ev(C,R,C.cn(xi))))
        # Six earlier and both extras. Compute the exact degree-six
        # observability polynomial, then the strict pre-clean single fit.
        B=tr([[(jp(conv(h,row),j)-lin(H,j)*pow(HT,-1,p)*jp(conv(h,row),theta))%p
               for j in Omit] for row in Ubas])
        S=[[[B[i][j],-Omit[i]%p] if i==j else [B[i][j]] for j in range(4)] for i in range(4)]
        Rows=[[[v] for v in c]]
        for _ in range(3):
            new=[]
            for j in range(4):
                v=[]
                for i in range(4):v=pa(f,v,pm(f,Rows[-1][i],S[i][j]))
                new.append(v)
            Rows.append(new)
        O=polydet(f,Rows)
        assert len(O)==7
        guard("O_degree",O[-1])
        C=Monic(f,ps(f,O,pow(O[-1],-1,p)))
        guard("O_simple",C.norm(ev(C,list(map(C.cn,deriv(O))),C.x)))
        W=[ev(C,list(map(C.cn,q)),C.x) for q in signed_cofs(f,Rows[:3])]
        for w in W:guard("O_cofactor",C.norm(w))
        U0=interp(C,W,Ubas)
        Frel=[C.mul(C.cn(v),C.inv(w)) for v,w in zip(F,W)]
        z0=rs(C,Frel)
        guard("one_late_pivot",C.norm(z0))
        z=C.mul(rs(C,(C.mul(v,C.cn(u)) for v,u in zip(Frel,Omit))),C.inv(z0))
        for j in (0,theta,A):guard("one_late_no_special",C.norm(C.sub(z,C.cn(j))))
        pbc=list(map(C.cn,pb)); pz=ev(C,pbc,z);uz=ev(C,U0,z)
        pv=C.norm(pz)
        if not pv and p==1237:
            bad.append((theta,A,"late root is a fixed omitted root"))
            continue
        guard("one_late_pb_unit",pv)
        guard("one_late_u_unit",C.norm(uz))
        Q=pa(C,pbc,ps(C,U0,C.neg(C.mul(pz,C.inv(uz)))))
        R3,rem=horner_quot(C,Q,z)
        assert rem==C.zero and len(R3)==4 and R3[-1]==C.one
        F4=pm(C,xsub(C,A),R3)
        P0c=list(map(C.cn,P0))
        src=pm(C,pm(C,[C.zero,C.one],xsub(C,theta)),pa(C,P0c,ps(C,F4,C.cn(-429))))
        assert len(src)<=6
        E=Monic(C,F4)
        p0=ev(E,list(map(E.emb,P0c)),E.x)
        guard("preclean_P0_unit",E.norm(p0))
        interp0=E.mul(ev(E,list(map(E.emb,integ(C,src))),E.x),E.inv(p0))[0]
        nz=C.norm(interp0)
        if not nz and p in (1237,1361):
            bad.append((theta,A,"zero strict-prefix coefficient"))
            continue
        guard("preclean_nonzero",nz)
    assert bad=={
        1237:[(731,435,"late root is a fixed omitted root"),(803,1054,"zero strict-prefix coefficient")],
        1361:[(937,610,"zero strict-prefix coefficient")],202751:[],202987:[],
    }[p]
    assert len(roots)*(len(roots)-1)==30
    assert counts["four_one_extra"]==counts["head_remainder_at_theta"]==counts["head_remainder_at_xi"]==60
    assert counts["four_both_extra"]==30 and counts["preclean_nonzero"]==30-len(bad)
    print(p, sum(counts.values()), dict(products), "nonproof-place collisions:",bad)
print("Rank-three headed residual and strict pre-clean fit: complete fixed root enumeration.")
