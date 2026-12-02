import argparse
from collections import Counter
from itertools import combinations
from math import comb, factorial, prod
import json
from pathlib import Path
from flint import fmpz_mod_mpoly_ctx, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
import fixed_data  # noqa: F401, byte-pinned fixed Lobatto data
from replay import setup, tables, ROOTS, D
from replay_flint import form_m, form_f, moment_norm, dn, as_univariate

terms=json.loads(Path(__file__).with_name("norm.json").read_text())
G=(0,*D)
RES=(2,3,4,5,6)

def resident(k,p):
    if k.degree() == 1:
        C=fmpz_mod_poly_ctx(p)
        assert k.is_monic()
        K=fq_default_ctx(modulus=C([int(v) for v in k.coeffs()]),var='s')
    else:
        K=fq_default_ctx(modulus=k.monic(),var='s')
    F=fq_default_poly_ctx(K)
    return K,F,K.gen()

def gates(B,a,b,e,X,V,four,clean,rho,A,S):
    # Division-free cancelled factors, including when a ratio reduces to zero.
    ca=a**3*(a-2*b)
    cb=b**3*(2*a-b)
    def cterm(t,sites):
        tail=prod(rho[r] for r in sites if r not in (a,b,t))
        if t==a:return ca*(b-a)*tail
        if t==b:return cb*(a-b)*tail
        return (ca*(b-t)*rho[a]+cb*(a-t)*rho[b])*tail
    K3=sum(clean[r]*cterm(r,X) for r in X)
    T3=sum(cterm(t,V)*sum(rho[r]*four[t][r] for r in V) for t in V)
    return (A+e*S)*K3,T3

def finite_shapes(B,beta,z,R,X,p5,rho,K):
    # Reconstruct true sixth ratio without introducing a moving pivot.
    g={r:beta[r]*B.at([(i+1)*v for i,v in enumerate(D)],(1-r)%B.p)%B.p for r in R}
    ci=B.cards(R)
    cj=B.cards(X)
    I={r:B.J(p5,r) for r in R}
    assert all(g.values()) and all(I.values())
    rr=dict(rho)
    rr[z]=-sum(rr[r]*I[r]*ci[r][5] for r in X)*B.inv(I[z]*ci[z][5])
    q=[sum(rr[r]*B.inv(g[r])*c[i] for r,c in ci.items()) for i in range(6)]
    y=[sum(rr[r]*I[r]*c[i] for r,c in cj.items()) for i in range(5)]
    def flip(f):
        return [sum((-1)**i*comb(j,i)*f[j] for j in range(i,len(f))) for i in range(len(f))]
    return flip(q),flip(y),rr

def W_basis(B,z):
    p=B.p
    al=(1-z)%p
    out=[]
    for m in range(2,5):
        v=[0]*5; v[m]=1
        v[1]=-12*m*pow(al,m-1,p)*B.inv((m+2)*(m+3))%p
        v[0]=6*(m-1)*pow(al,m,p)*B.inv((m+2)*(m+3))%p
        out.append(v)
    assert all(B.J([0]+v,al)==B.J([0,0]+v,al)==0 for v in out)
    return out

def hom_norm(F,W,modulus=None):
    # All polynomial powers go through mod to keep extension arithmetic bounded.
    def red(f):
        return f if modulus is None else f % modulus
    factors=[W[4],-W[3],W[2],-W[1],W[0]]
    z=[F([1])]
    mx=[15,8,7,12,9]
    pp=[]
    for f,m in zip(factors,mx):
        ways=[F([1])]
        for _ in range(m):
            ways.append(red(ways[-1]*f))
        pp.append(ways)
    ans=F([])
    for ex,a in terms:
        if a%F.characteristic()==0:continue
        v=pp[0][15-sum(ex)]
        if v.is_zero():continue
        for i in range(4):
            if ex[i]:
                v=red(v*pp[i+1][ex[i]])
                if v.is_zero():break
        ans+=a*v
    return red(ans)

def hull_test(B,beta,z,R,X,p5,rho,K,F,cnt):
    q,r,rr=finite_shapes(B,beta,z,R,X,p5,rho,K)
    Q=F(q); Rv=F(r)
    assert not Q.is_zero() and not Rv.is_zero()
    gg=Q.gcd(Rv)
    assert gg.degree()==0, ("finite Q/R common root", B.p, z, Q, Rv, gg)
    w=W_basis(B,z); al=(1-z)%B.p
    JQ=sum(q[i]*B.inv(i+1)*pow(al,i+1,B.p) for i in range(6))
    L=[q[0]*B.J(v,al)-v[0]*JQ for v in w]
    ws=[F([K(a) for a in f]) for f in w]
    Wco=[sum(g[i]*(L[(j+1)%3]*ws[(j+2)%3]-L[(j+2)%3]*ws[(j+1)%3])
               for j,g in enumerate(w)) for i in range(5)]
    assert all(isinstance(u,type(Q)) for u in Wco)
    nrm=hom_norm(F,Wco,Q)
    gcd=Q.gcd(nrm)
    cnt['multiplicityPoleDegrees']+=Q.degree()*K.degree()
    cnt['multiplicityPassingHT']+=K.degree()
    cnt['poleFinite']+=Q.degree()
    assert gcd.degree()==0, ('finite third-law pole', B.p, z, Q, gcd)
    if Q.degree()<5:
        # Infinity [1:0] is covered separately, never passed to affine gcd.
        assert Rv.degree()==4   # Its homogeneous quartic is then nonzero.
        inf=[F([L[1]*K(w[0][i])-L[0]*K(w[1][i])]) for i in range(5)]
        assert inf[-1].is_zero()
        val=hom_norm(F,inf)
        assert not val.is_zero()
        cnt['poleInfinity']+=1
    cnt[f'Qdegree{Q.degree()}']+=1
    if any(v.is_zero() for v in rr.values()):cnt['ratioZero']+=1
    if Rv.degree()!=4:cnt['revDegreeLoss']+=1
    return gcd, Q

def normalized_m(B,p5,A,S):
    m=moment_norm(A,S)
    if all(v.is_zero() for v in m[1:]):
        assert A.is_zero()
        possible=[j for j in RES if (1-j*S).is_zero()]
        assert len(possible)==1
        j=possible[0]
        m=[S*0]*7
        m[1]=S*0+p5[j]
        m[j]=-p5[1]+S*0
    return m

def evaluate(B,p5,w,A,S,args,C):
    a,b,e,X,V,four,clean=args
    rho=form_m(normalized_m(B,p5,A,S),w)
    h,t=gates(B,a,b,e,X,V,four,clean,rho,A,S)
    if not h.is_zero() or not t.is_zero():
        C['projectiveHOrTRejected']+=1
        return
    C['passedHT']+=1
    return rho

def factors(f):
    lc, ff = f.factor()
    assert sum(k.degree()*m for k,m in ff) == f.degree()
    assert lc*prod(k**m for k,m in ff) == f
    return ff


def run(p,limit=None,debug=False):
    B,R,beta=setup(p)
    C=fmpz_mod_poly_ctx(p)
    U=fmpz_mod_mpoly_ctx.get(('A','S'),p,'lex')
    A,S=U.gens()
    x=C.gen()
    rr=prod((x-B.inv(j))**(3*(j-1)) for j in range(2,6))
    totals=Counter(); fixed=Counter(); missed=[]
    for z in R:
        by_z=Counter(); fix_z=Counter()
        for e in (r for r in R if r!=z):
            X,V,p5,w,four,clean=tables(B,R,beta,z,e)
            f=form_f(B,A,S,p5)
            for a,b in combinations(V,2):
                args=(a,b,e,X,V,four,clean)
                rho=form_m(moment_norm(A,S),w)
                h,t=gates(B,*args,rho,A,S)
                rH,r0=divmod(as_univariate(f.resultant(h,0),C,54),rr)
                rT,t0=divmod(as_univariate(f.resultant(t,0),C,53),rr)
                assert r0.is_zero() and t0.is_zero()
                pairs=rH.gcd(rT)
                assert pairs.degree()==19
                stats=Counter()
                for fac,j in factors(pairs):
                    ks,FS,s=resident(fac,p)
                    a0=FS([0,1])
                    fs=form_f(B,a0,s,p5)
                    ro=form_m(moment_norm(a0,s),w)
                    h0,t0=gates(B,*args,ro,a0,s)
                    common=fs.gcd(h0).gcd(t0)
                    stats[f'commonA{common.degree()}_s'+('1' if fac.degree()==1 else 'big')]+=1
                    if common.degree()==0:
                        stats['noSameA']+=1; continue
                    for aa,k in factors(common):
                        if aa.degree()==1:
                            aval=-aa[0]/aa[1]
                            cand=evaluate(B,p5,w,aval,s,args,stats)
                            if cand is None:continue
                            g,q=hull_test(B,beta,z,R,X,p5,cand,ks,FS,stats)
                            if debug and g.degree()>0:print("finite",p,z,e,a,b,fac.degree(),fac,aa,g,flush=True)
                        elif fac.degree()==1:
                            assert all(u.is_zero() or u.frobenius()==u for u in aa.coeffs())
                            mod=C([int(u) for u in aa.coeffs()])
                            ka,FA,v=resident(mod,p)
                            sv=ka(int(s))
                            cand=evaluate(B,p5,w,v,sv,args,stats)
                            if cand is None:continue
                            g,q=hull_test(B,beta,z,R,X,p5,cand,ka,FA,stats)
                            if debug and g.degree()>0:print("finiteA",p,z,e,a,b,fac,mod,g,flush=True)
                        else:
                            missed.append((p,z,e,a,b,fac.degree(),aa.degree()))
                # Exact resonance (as opposed to a generic point reducing to it).
                for j in RES:
                    sv=B.inv(j)
                    K0,F0,s=resident(x-sv,p)
                    a0=K0(0)
                    mm=[K0(0)]*7;mm[1]=K0(p5[j]);mm[j]=K0(-p5[1])
                    ro=form_m(mm,w)
                    hv,tv=gates(B,*args,ro,a0,s)
                    if hv.is_zero() and tv.is_zero():
                        g,q=hull_test(B,beta,z,R,X,p5,ro,K0,F0,fix_z)
                        if debug and g.degree()>0:print('fixedA0',p,z,e,a,b,j,g,flush=True)
                    else:fix_z['projectiveHOrTRejectedA0']+=1
                    if j>5:continue
                    fs= form_f(B,x,sv,p5)
                    ft,rm=divmod(fs,x**(j-1)); assert rm.is_zero() and int(ft[0])!=0
                    for aa,k in factors(ft):
                        ka,FA,v=resident(aa,p)
                        cand=evaluate(B,p5,w,v,ka(sv),args,fix_z)
                        if cand is None:continue
                        g,q=hull_test(B,beta,z,R,X,p5,cand,ka,FA,fix_z)
                        if debug and g.degree()>0:print('fixedA',p,z,e,a,b,j,g,flush=True)
                stats['chronologies']+=1
                by_z.update(stats)
                if limit and totals['chronologies']+by_z['chronologies']>=limit:break
            if limit and totals['chronologies']+by_z['chronologies']>=limit:break
        totals.update(by_z);fixed.update(fix_z)
        print(p,'z=',z,'residues',dict(by_z),'exact resonances',dict(fix_z),flush=True)
        if limit and totals['chronologies']>=limit:break
    if limit is None:
        assert not missed
        assert totals['chronologies']==180
        assert totals['multiplicityPassingHT']==2880 and totals['multiplicityPoleDegrees']==14400
        assert fixed['multiplicityPassingHT']==540 and fixed['multiplicityPoleDegrees']==2700
        assert not totals['poleInfinity'] and not fixed['poleInfinity']
        assert {i for i in totals if i.startswith('Qdegree')}=={'Qdegree5'}
        assert {i for i in fixed if i.startswith('Qdegree')}=={'Qdegree5'}
    print('TOTAL',p,dict(totals),'FIXED',dict(fixed),'MISSED',missed,flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--prime',type=int)
    ap.add_argument('--limit',type=int)
    ap.add_argument('--debug',action='store_true')
    ns=ap.parse_args()
    for p in ([ns.prime] if ns.prime else ROOTS):run(p,ns.limit,ns.debug)
