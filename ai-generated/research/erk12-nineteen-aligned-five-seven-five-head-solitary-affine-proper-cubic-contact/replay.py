"""Replay both exact projections and every guarded finite source fibre."""
import sys,json,time
from math import prod
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from source import HP, t, one, univ, texact, source, res, hom

if len(sys.argv)<2 or sys.argv[1] not in ('mid','quartic'):
    raise SystemExit('usage: replay.py {mid|quartic} [--json]')
def say(*s,**kw):print(*s,**kw,file=sys.stderr)

PRIME=709
XI=355 if 'mid' in sys.argv else 598

def pprem(a,m):
    if not a or a.degree()<m.degree():return a
    return a-(a//m)*m

def source_fibres(L,f,o,g,fct):
    S,T=(univ(L[i]) for i in ['S','T'])
    W=3*T*T-15*T*S+20*S*S
    Hk=texact(univ(hom(L['H'],L['k'],L['S'])),W)
    assert Hk.degree()==12
    A4=texact(fct[-3],Hk)
    BF=L['B'].divscalar(t*t*W)
    HS=HP([-t,one])
    return ((A4,BF,3),(fct[-2],BF,1),(fct[-1],HS,1))

def guarded_divisions(modus,poly,L,divs):
    """Divide by a literal linear guard only after an exact zero remainder."""
    red=lambda v:pprem(v,modus)
    A=[red(a) for a in poly.v]
    u,v=red(L[1]),red(L[0])
    for i in range(divs):
        d=len(A)-1
        up=[one];vp=[one]
        for j in range(d):
            up.append(red(up[-1]*u));vp.append(red(-vp[-1]*v))
        q=[red(sum(red(A[j+k+1]*red(vp[k]*up[d-1-k]))
                   for k in range(d-j))) for j in range(d)]
        rem=red(red(A[0]*up[d])-red(v*q[0]))
        assert not rem
        for j in range(1,d):
            assert not red(red(A[j]*up[d])-red(v*q[j])-red(u*q[j-1]))
        assert not red(red(A[d]*up[d])-red(u*q[-1]))
        A=q
    return HP(A)

def cert_fibre(modus,gates,L,divs):
    m=modus.monic()
    assert [len(g.v)-1 for g in gates]==[4,9,14]
    Q=[guarded_divisions(m,F,L,divs) for F in gates]
    say('  exact pseudo divisions done, h degrees',[len(g.v)-1 for g in Q],flush=True)
    zm=m.mod_at(PRIME,XI)
    assert zm.degree()==m.degree() and zm.leading_coefficient()==1
    slope=pprem(L[1],m).mod_at(PRIME,XI)
    assert zm.gcd(slope).degree()==0
    FA=fmpz_mod_poly_ctx(PRIME)
    pairs=[]
    factors=zm.factor()[1]
    assert prod([a**k for a,k in factors],start=FA(1))==zm
    FQ=[a.mod_at(PRIME,XI) for f in Q for a in f.v]
    lengths=[len(z.v) for z in Q]
    off=[0,lengths[0],lengths[0]+lengths[1]]
    for z,k in factors:
        assert z.is_irreducible()
        if z.degree()<=1:
            t0=-z[0]; P=FA
            vals=[int(a(t0)) for a in FQ]
        else:
            K=fq_default_ctx(modulus=z,var='t')
            P=fq_default_poly_ctx(K)
            t0=K.gen()
            vals=[]
            for a in FQ:
                sm=K.zero()
                for aa in reversed(a.coeffs()):sm=sm*t0+int(aa)
                vals.append(sm)
        E,O,S=[P(vals[k:k+l]) for k,l in zip(off,lengths)]
        assert [E.degree(),O.degree(),S.degree()]==[4-divs,9-divs,14-divs]
        pairs.append((z,E,O,S))
    lam=1
    assert all(E.gcd(O+S).degree()==0 for _,E,O,S in pairs)
    say('  residue t degrees',[(f.degree(),k) for f,k in factors],
          'uniform combo',lam,'full degrees',4-divs,14-divs,flush=True)
    assert all(k==1 for z,k in factors)
    # E and O+S coefficients in the full t quotient (not only one factor).
    qE=[q.mod_at(PRIME,XI) for q in Q[0].v]
    qW=[(Q[1][i]+Q[2][i]).mod_at(PRIME,XI) for i in range(len(Q[2].v))]
    n,d=4-divs,14-divs
    u,v=[FA(0)]*d,[FA(0)]*n
    for z,E,O,S in pairs:
        W=O+S
        unit,s,b=E.xgcd(W)
        assert unit==1 and E.degree()==n and W.degree()==d
        assert s.degree()<d and b.degree()<n
        part=zm//z
        unit,inv,_=part.xgcd(z)
        assert unit==1
        pp=part*inv%zm
        to_p=lambda a: FA([int(e) for e in a.polynomial().coeffs()]) if z.degree()>1 else FA(int(a))
        for out,pol in ((u,s),(v,b)):
            for i in range(len(out)):out[i]=(out[i]+pp*to_p(pol[i]))%zm
    def prodcoeff(a,b,i):
        return sum((a[j]*b[i-j] for j in range(len(a)) if 0<=i-j<len(b)),start=FA(0))
    assert all((prodcoeff(qE,u,i)+prodcoeff(qW,v,i))%zm==int(i==0) for i in range(n+d))
    leaders=[]
    for A in (qE[-1],qW[-1]):
        unit,inv,_=A.xgcd(zm)
        assert unit==1
        leaders.append(inv%zm)
    enc=lambda a:[int(a[i]) for i in range(zm.degree())]
    return ([int(zm[i]) for i in range(zm.degree())],n,d,
            *[[enc(b) for b in aa] for aa in (qE,qW,u,v)],*[enc(x) for x in leaders])

def main():
    tm=time.time()
    L,f,o,g,tt=source()
    p,q=res(f,o),res(f,g)
    assert [p.degree(),q.degree()]==[539,990]
    D=prod((a**m for a,m in zip(tt,(22,25,1,15,3,1))),start=one)
    assert D.degree()==423
    pp,qq=texact(p,D),texact(q,D)
    assert [pp.degree(),qq.degree()]==[116,567]
    if 'mid' in sys.argv:assert (2*XI-1)%PRIME==0
    else:assert (66*XI**4-132*XI**3+84*XI**2-18*XI+1)%PRIME==0
    pp,qq=[a.mod_at(PRIME,XI) for a in (pp,qq)]
    assert [pp.degree(),qq.degree()]==[116,567]
    d,r=divmod(qq,pp)
    unit,u,v=pp.xgcd(r)
    assert d*pp+r==qq and unit==1 and u*pp+v*r==1
    enc=lambda a,n:[int(a[i]) for i in range(n)]
    pair=[enc(a,n) for a,n in zip((pp,qq,d,r,u,v),(117,568,452,116,116,116))]
    pair += [pow(pair[0][-1],-1,PRIME),pow(pair[1][-1],-1,PRIME)]
    say(sys.argv[1], 'projection degrees 539/990 → 116/567, residue leaders',
        pair[0][-1],pair[1][-1], 'xi',XI,'mod',PRIME,flush=True)
    bank=[]
    for a,l,m in source_fibres(L,f,o,g,tt):
        say('t degree',a.degree(),'exact dividend multiplicity',m,flush=True)
        bank.append(cert_fibre(a,(f,o,g),l,m))
    say('source replay total seconds',time.time()-tm,flush=True)
    if '--json' in sys.argv:
        print(json.dumps([XI,pair,bank],separators=(',',':')))

if __name__=='__main__':main()
