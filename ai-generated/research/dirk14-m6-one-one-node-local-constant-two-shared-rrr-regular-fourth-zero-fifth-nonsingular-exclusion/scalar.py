#!/usr/bin/env python3
"""Nonsingular actual fourth; outer r norm, true named fibers, sixth contacts."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, permutations
from math import isqrt
from os import environ, pathsep
from pathlib import Path
from runpy import run_path
from sys import argv
from flint import nmod_poly, nmod_mat, fmpz_mod_poly_ctx, fq_default_poly_ctx

assert len(argv) == 2 and argv[1] in ("fast", "direct")
direct=argv[1]=="direct"
here=Path(__file__).resolve().parent
roots=tuple(Path(x).resolve() for x in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
exact_name="dirk14-m6-one-one-node-local-constant-two-shared-rrr-regular-fourth-zero-fifth-exact-norm"
pin=dict(s.split("\t") for s in (here/"PINNED.tsv").read_text().splitlines()[1:])[exact_name]
ep=next(x/exact_name for x in roots if (x/exact_name/"SHA256SUMS").is_file()
        and sha256((x/exact_name/"SHA256SUMS").read_bytes()).hexdigest()==pin)
Q0=run_path(str(ep/"exact_guards.py"))
D0=(1,-27,225,-825,1485,-1287,429)
S4=tuple((t,(-1)**sum(t[i]>t[j] for i in range(4) for j in range(i+1,4))) for t in permutations(range(4)))

def det_syl_fq(A,B,m,n,zero,one):
    # Bounds, not a coercion to a higher-degree resultant after branching.
    assert A.degree()<=m and B.degree()<=n
    rows=[[A[k-j] if 0<=k-j<=m else zero for j in range(n)]
          +[B[k-j] if 0<=k-j<=n else zero for j in range(m)] for k in range(m+n)]
    D=one
    for i in range(m+n):
        j=next((j for j in range(i,m+n) if rows[j][i]!=zero),None)
        if j is None:return zero
        if i!=j:rows[i],rows[j]=rows[j],rows[i];D=-D
        h=rows[i][i];D*=h
        for j in range(i+1,m+n):
            t=rows[j][i]/h
            for k in range(i+1,m+n):rows[j][k]-=t*rows[i][k]
    return D

def norm(xc,co,zero,one,fraction):
    # xc: lower coefficients of monic scale quartic. co: its element.
    if not direct:
        cols=[]
        for j in range(4):
            a=[zero]*j+list(co)
            while len(a)>4:
                d=len(a)-5;v=a[-1]
                for k,c in enumerate(xc):a[d+k]-=v*c
                a=a[:-1]
            cols.append(a)
        out=zero
        for s,sign in S4:
            u=one
            for j,i in enumerate(s):u*=cols[j][i]
            out+=sign*u
        return out
    # Independent multiply-by-w recurrence and Newton's determinant identities.
    col=list(co);cols=[col]
    for _ in range(3):
        t=col[3]
        col=[-t*xc[0]]+[col[i-1]-t*xc[i] for i in range(1,4)]
        cols.append(col)
    M=[list(row) for row in zip(*cols)]
    W=M;trace=[];E=[one]
    for k in range(1,5):
        trace.append(sum((W[i][i] for i in range(4)),zero))
        E.append(fraction(sum(((-1)**i*E[k-1-i]*t for i,t in enumerate(trace)),zero),k))
        if k<4:
            W=[[sum((W[i][j]*M[j][h] for j in range(4)),zero) for h in range(4)] for i in range(4)]
    return E[-1]

for prime in (202751,202987):
    assert prime>412+4 and 429%prime and all(prime%i for i in range(2,isqrt(prime)+1))
    P=lambda a=():nmod_poly(list(a),prime)
    rr,O,Z=P((0,1)),P((1,)),P()
    inv=lambda v:pow(int(v)%prime,-1,prime)
    rval=lambda u:int(u.numerator)%prime*inv(u.denominator)%prime
    R=lambda f:P(map(rval,f))
    A=list(map(R,Q0["A"]));q=list(map(R,Q0["q"]));v=list(map(R,Q0["v"]))
    H,G,D,J,M,Kg,S=(R(Q0[k]) for k in ("H","G","D","J","M","Kg","S"))
    ps=list(map(R,Q0["ps"]));basis=tuple(tuple(map(R,x)) for x in Q0["gam"])
    t0=R(Q0["t"]);Sclock=tuple(map(R,Q0["AA"]))
    exterior=rr**64*(rr+1)**40*(rr-2)**8*(2*rr-1)**8*M**16*J**8*Kg**4*S**8
    guard=rr*(rr-1)*(rr+1)*(rr-2)*(2*rr-1)*H*M
    assert exterior.degree()==272
    assert [f.degree() for f in (J,Kg,S)]==[2,2,12]
    assert all(f.gcd(guard).degree()==0 for f in (J,Kg,S))
    assert all(f.gcd(g).degree()==0 for f,g in combinations((J,Kg,S),2))
    d=P(D0)
    grid=tuple(sorted(int(s) for s,m in d.roots() if m==1))
    assert len(grid)==6 and 0 not in grid and 1 not in grid and {(1-s)%prime for s in grid}==set(grid)
    rr0=P([429])
    for h in grid:rr0*=rr-h
    assert rr0==d
    md=fmpz_mod_poly_ctx(prime)
    summary=Counter()
    digest=sha256()
    def evaluate(psi,gamma,t):
        a=P(int(c(t)) for c in A)
        b=norm([int(u(t)) for u in psi[:-1]],
               [P(int(z(t)) for z in row) for row in gamma],Z,O,lambda u,k:u*inv(k))
        assert a.degree()<=5 and b.degree()<=16
        if not direct and a.degree()==5 and b.degree()==16:return int(a.resultant(b))
        ca=[[int(a[k-j]) if 0<=k-j<=5 else 0 for j in range(16)] for k in range(21)]
        cb=[[int(b[k-j]) if 0<=k-j<=16 else 0 for j in range(5)] for k in range(21)]
        return int(nmod_mat([u+v for u,v in zip(ca,cb)],prime).det())
    def interp(eval_here,deg):
        c=[eval_here(j) for j in range(deg+1)]
        ans,b=Z,O
        for j in range(deg+1):
            ans+=c[0]*b
            b=b*(rr-j)*inv(j+1)
            c=[(a-b)%prime for a,b in zip(c[1:],c)]
        assert all(int(ans(j))==eval_here(j) for j in range(deg+1,deg+5))
        return ans

    for s,t in combinations(grid,2):
        W=O
        for h in grid:
            if h not in (s,t):W*=rr-h
        la=tuple(int(c) for c in W)
        assert len(la)==5 and la[0]!=0 and la[4]==1
        psi=[u*c for u,c in zip(ps,la[:-1])]+[O]
        gamma=[[a*c for a in row] for row,c in zip(basis,la)]
        F=interp(lambda t:evaluate(psi,gamma,t),412)
        assert F.degree()==412 and F[412]!=0
        residual,remainder=divmod(F,exterior)
        assert remainder.is_zero() and residual.degree()==140 and residual[140]!=0
        assert residual.gcd(exterior*guard).degree()==0
        digest.update((repr((s,t,tuple(int(c) for c in residual)))+"\n").encode())
        counts=Counter()
        for name,f0,n0,n1 in (("outside",residual,5,16),("J",J,3,12),("K",Kg,4,16),("S",S,3,16)):
            lc,factors=f0.factor()
            assert int(lc)==int(f0[f0.degree()]) and lc!=0
            combined=P([int(lc)])
            for g,multiplicity in factors:
                assert multiplicity==1 and int(g[g.degree()])==1
                md0=md([int(c) for c in g]);assert md0.is_irreducible()
                Fq=fq_default_poly_ctx(modulus=md0)
                assert [int(c) for c in Fq.base_field().modulus()]==[int(c) for c in g]
                r=Fq.base_field().gen()
                x,one,zero=Fq([0,1]),Fq([1])[0],Fq([])[0]
                X1,X0=Fq([1]),Fq([])
                e=lambda p:Fq([int(c) for c in p])(r)
                n=g.degree()
                combined*=g
                assert e(f0)==zero and e(guard)!=zero
                A1=Fq([e(c) for c in A])
                pc=[e(c) for c in psi[:-1]]
                gc=[Fq([e(c) for c in row]) for row in gamma]
                nt=norm(pc,gc,X0,X1,lambda p,k:p/k)
                h=r*r-4*r+1
                Dv=r*(r+1);zeta=-Dv/h
                if name=="K":
                    A1,re=divmod(A1,x)
                    assert re.is_zero()
                elif name=="S":
                    singular=e(t0)
                    assert Fq([e(c) for c in q])(singular)==Fq([e(c) for c in v])(singular)==zero
                    A1,re=divmod(A1,(x-singular)**2)
                    assert re.is_zero() and A1==Fq([e(c) for c in Sclock])
                assert (A1.degree(),nt.degree())==(n0,n1) and A1[n0]*nt[n1]!=zero
                gr=A1.gcd(nt)
                if name!="outside":
                    assert gr.degree()==0
                    if direct:assert det_syl_fq(A1,nt,n0,n1,zero,one)!=zero
                    counts[name]+=n
                    continue
                assert gr.degree()==1 and gr[1]!=zero
                m=-gr[0]/gr[1]
                assert m not in (zero,one,r,zeta)
                assert A1(m)==nt(m)==zero
                qv=Fq([e(c) for c in q])(m);vv=Fq([e(c) for c in v])(m)
                assert qv*vv!=zero
                ppsi=Fq(pc+[one]);pgamma=Fq([p(m) for p in gc])
                assert ppsi.degree()==4 and pgamma.degree()==3 and ppsi[4]*pgamma[3]!=zero
                gw=ppsi.gcd(pgamma)
                assert gw.degree()==1 and gw[1]!=zero
                w=-gw[0]/gw[1]
                assert w!=zero and ppsi(w)==pgamma(w)==zero
                scale=w/Dv
                lm=Fq([c*scale**j for j,c in enumerate(la)])
                marks=(s/scale,t/scale)
                old=(one,r,zeta,m)
                assert all(a!=b for j,a in enumerate(old+(zero,)+marks) for b in (old+(zero,)+marks)[:j])
                Un=-(2*r-1)*(2-r)*lm/12
                Vn=((2-r)*lm(one)*(x-r)-((2*r-1)/r**3)*lm(r)*(x-1))/(r-1)
                assert Un.degree()==4 and Vn.degree()==1
                assert all(Un(a)*Vn(a)!=zero for a in old)
                u=Un(m)/Vn(m)
                assert u*qv==m*m*vv
                I=lambda f:Fq([zero]+[a/(j+1) for j,a in enumerate(f)])
                p3=x*(x-r)*(x-1);ph=I(p3)
                ell=Fq([r*(r+1),-6*(r-1)**2])/(5*(2-r)*(2*r-1))
                p4=(x-zeta)*p3
                j0,j1=I(p4),I(x*p4)
                assert all(ph(a)*Vn(a)==Un(a) and I(x*p3)(a)==ell(a)*ph(a) for a in old[:3])
                # Genuine fourth contrast, independent of the projected A and of vanishing a coefficient.
                E0=(p4*I(ph)-ph*j0)(m)
                E1=(-p4*(x-ell)+j0+ph*(ell-zeta))(m)
                E2=zeta-ell(m)
                assert E0+u*E1+u*u*E2==zero
                ratios=tuple(ph(a) for a in old[:3])+(u,)
                assert all(c!=zero for c in ratios)
                def fit(cs,ys):
                    if direct:
                        dd=list(ys)
                        for k in range(1,len(cs)):
                            for j in range(len(cs)-1,k-1,-1):
                                dd[j]=(dd[j]-dd[j-1])/(cs[j]-cs[j-k])
                        out=X0
                        for a,c in reversed(tuple(zip(cs,dd))):out=out*(x-a)+c
                    else:
                        out=X0
                        for i,a in enumerate(cs):
                            h=Fq([ys[i]])
                            for j,b in enumerate(cs):
                                if j!=i:h*=(x-b)/(a-b)
                            out+=h
                    assert all(out(a)==c for a,c in zip(cs,ys))
                    return out
                p5=p4*(x-m)
                I1,I2=I(p5),I(x*p5)
                V1=fit(old,[I1(a)/b for a,b in zip(old,ratios)])
                assert V1(zero)==zero
                V2=fit(old+(zero,),[I2(a)/b for a,b in zip(old,ratios)]+[zero])
                if direct:
                    A2=fit(old[:3],[j1(a)/ph(a) for a in old[:3]])
                    l=ell-zeta
                    h3=(x-1)*(x-r)*(x-zeta)
                    assert V1==A2-m*l-(A2(zero)-m*l(zero))*h3/h3(zero)
                assert all(I1(j)*V2(j)-I2(j)*V1(j)!=zero for j in marks)
                F1,rem=divmod(I1*Vn-Un*V1,p5)
                assert rem.is_zero()
                F2,rem=divmod(I2*Vn-Un*V2,p5)
                assert rem.is_zero()
                assert (F1.degree(),F2.degree())==(2,3)
                assert F1.gcd(F2).degree()==0
                if direct:assert det_syl_fq(F1,F2,2,3,zero,one)!=zero
                counts["outside"]+=n
                counts["marked"]+=2*n
            assert combined==f0
        assert counts=={"outside":140,"marked":280,"J":2,"K":2,"S":12}
        summary.update(counts)
    assert summary=={"outside":2100,"marked":4200,"J":30,"K":30,"S":180}
    print(prime,"15 degree-412 norms, 15 degree-140 exact quotients")
    print(prime,"30 J (3,12), 30 K (4,16), 180 S (3,16) nonzero true clock determinants")
    print(prime,"2100 guarded fourth/scale lifts, 4200 true marked and 2100 regular (2,3) sixth rejects")
    print(prime,"degree-140 coefficient stream",digest.hexdigest())
