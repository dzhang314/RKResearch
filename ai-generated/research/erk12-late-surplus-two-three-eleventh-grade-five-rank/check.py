#!/usr/bin/env python3
"""Full characteristic-zero projection of equal genuine charges, with original scale checks."""
from pathlib import Path
import importlib.util,flint,sympy as sy,contextlib,io
from collections import Counter
Q=flint.fmpq_poly;ZP=flint.fmpz_poly
HERE=Path(__file__).resolve().parent
def original():
    path=HERE.parent/'erk12-late-surplus-two-three-no-early-clean-terminal'/'check.py'
    ss=importlib.util.spec_from_file_location('original_early',path);q=importlib.util.module_from_spec(ss);ss.loader.exec_module(q)
    return q,q.original(True)
def main():
    m,dat=original();ctx=m.ctx;Z,R,T,X=ctx.gens()
    A=ctx.from_dict(dat['A']);Zq=ctx.from_dict(dat['Zq']);fr=ctx.from_dict(dat['fr']);M=ctx.from_dict(dat['M'])
    path=HERE.parent/'erk12-nineteen-protected-two-five-q-first-affine-zero-early-determinant'/'replay.py'
    ns={};raw=path.read_text();part=raw.split('fr,fx=')[0]+raw[raw.index('fr=next('):raw.index('\nR3=pri(')]
    with contextlib.redirect_stdout(io.StringIO()):exec(compile(part,str(path),'exec'),ns)
    z,r,x,Y=[ns[k] for k in ('z','r','x','Y')];C,tau,K,Er,E,D=[ns[k] for k in ('C','tau','K','Er','E','D')]
    assert ns['fp'](ns['a2'])==A and ns['fp'](ns['Zq'])==Zq and ns['fp'](ns['fr'])==fr
    P=-K(Y)*sy.diff(K(Y),Y)-5*C*Er(Y)
    delta=sy.factor((D(Y)*P+tau*ns['Bstar'])/(D(Y)*E(Y)))  # delta_Y - 5*tau
    g,h=[ns['fp'](u.subs(Y,x)) for u in sy.fraction(delta)]
    assert g.degrees()==h.degrees()==(9,5,0,2)
    def co(f,i,j):
        d={}
        for k,v in f.to_dict().items():
            if k[i]!=j:continue
            it=list(k);it[i]=0;d[tuple(it)]=v
        return ctx.from_dict(d)
    def prim(f):return f//f.content()
    def same(f,g):return prim(f) in (prim(g),-prim(g))
    a,b,c=[co(A,3,j) for j in [2,1,0]]; zz=[co(Zq,3,i) for i in range(4)]
    s0=prim(a*a*zz[0]-a*c*zz[2]+b*c*zz[3]);s1=prim(a*a*zz[1]-a*b*zz[2]-a*c*zz[3]+b*b*zz[3])
    common=s0.gcd(s1);assert common in (Z-2,2-Z);s0//=common;s1//=common
    assert [f.degrees() for f in (fr,s0,s1)]==[(4,4,5,0),(20,11,5,0),(20,10,5,0)]
    def linear(f):
        # a * f mod A suffices for quadratics, common nonzero factor does not affect equality.
        f0,f1,f2=[co(f,3,i) for i in range(3)]
        return a*f0-c*f2,a*f1-b*f2
    g0,g1=linear(g);h0,h1=linear(h)
    DD=prim(g1*h0-g0*h1);cf,ff=DD.factor();back=ctx.constant(int(cf))
    for f,e in ff:back*=f**e
    assert back==DD
    # Single a, rather than three powers, because the quadratic pseudoremainder was not padded.
    assert sorted((f.degrees()[0],f.degrees()[1],int(e)) for f,e in ff)==[(3,2,2),(8,2,1),(8,4,1),(11,7,1)]
    G=next(f for f,e in ff if f.degrees()[:2]==(11,7))
    u0=(ns['P']*(3+z+r)-5*(z*z-7*z+12))/(5*(z-2)**2)
    g2=ns['fp'](sy.fraction(sy.factor(ns['Q'].subs(Y,u0)))[0])
    qrad=ns['fp'](sy.fraction(sy.factor(ns['Q'].subs(Y,r)))[0])
    assert all(any(same(h,f) for f,e in ff) for h in (g2,qrad,a))
    assert g2.degrees()[:2]==(8,2) and qrad.degrees()[:2]==(3,2)
    el=prim(M.resultant(G,'r'));U=m.uni(el,0);assert U.degree()==1725
    vu,fs=U.factor();back=ZP([vu])
    for f,e in fs:back*=f**e
    assert back==U
    Z0=ZP([0,1]);h2=3*Z0**2-6*Z0-4;h3=9*Z0**3-39*Z0**2+50*Z0-12
    h7=18*Z0**7-159*Z0**6+320*Z0**5+1223*Z0**4-7174*Z0**3+14060*Z0**2-12400*Z0+4000
    known=Z0**293*(Z0-1)**12*(Z0-2)**210*(Z0-3)**105*(Z0-4)**13*(3*Z0-5)**60*(3*Z0**2-15*Z0+20)**70*(9*Z0**2-46*Z0+60)**105*h2**12*h3**30*h7**5
    h533,rem=divmod(U,known);assert not rem
    if h533.leading_coefficient()<0:h533=-h533
    assert h533.degree()==533 and all(any(v==f for f,e in fs) for v in [h2,h3,h7,h533])
    print('two original tenth roots and equal charge: exact determinant factors (3,2)^2,(8,2),(8,4),(11,7); complete degree-1725 factorization; nontrivial fields 2,3,7,533')
    def line(f,p,zz,i,rr=None):
        d=f.to_dict();cs=[0]*(1+max(k[i] for k in d))
        for k,v in d.items():
            assert not k[3] and (i!=1 or not k[2])
            v=int(v)*pow(zz,k[0],p)
            if i==2:v*=pow(rr,k[1],p)
            cs[k[i]]=(cs[k[i]]+v)%p
        return flint.nmod_poly(cs,p)
    for fld,z0,r0 in ((h7,11,54),(h533,75,15)):
        p=101;fd=flint.nmod_poly([int(v)%p for v in fld],p)
        assert fd.degree()==fld.degree() and fd(z0)==0 and fd.derivative()(z0)!=0
        gg,mm=[line(f,p,z0,1) for f in (G,M)]
        assert (gg.degree(),mm.degree())==(7,85) and gg.gcd(mm)==flint.nmod_poly([-r0,1],p)
        ti=[line(f,p,z0,2,r0) for f in (fr,s0,s1)]
        assert [v.degree() for v in ti]==[5,5,5] and ti[0].gcd(ti[1]).gcd(ti[2]).degree()==0
        print('field',fld.degree(),'simple 101 place z=',z0,'forces r=',r0,'; all three original scale equations retain degree five, gcd one')
    # Exact field arithmetic in both small fields; do not discard a clock solely on its residue.
    src=HERE.parent/'erk12-late-surplus-two-three-one-free-clock'/'check.py';ss=src.read_text()
    vv={};exec(compile(ss[ss.index('class BadSplit'):ss.index('def doit(')],str(src),'exec'),vv)
    PR,BadSplit=vv['PR'],vv['BadSplit']
    for fld in (h2,h3):
        hpoly=Q(fld);zero=Q([]);one=Q([1]);fieldz=Q([0,1])%hpoly
        def inv(a):
            g,s,_=(a%hpoly).xgcd(hpoly);assert g.degree()==0;return s/g[0]%hpoly
        K=PR(zero,one,inv,lambda a,b:a*b%hpoly)
        def raw0(f):
            d=f.to_dict();rr=max(k[1] for k in d);nt=max(k[2] for k in d);cells={};out=[[zero]*(rr+1) for _ in range(nt+1)]
            for (i,j,k,l),v in d.items():
                assert l==0;cells.setdefault((j,k),{})[i]=int(v)
            for (j,k),cc in cells.items():out[k][j]=Q([cc.get(i,0) for i in range(max(cc)+1)])%hpoly
            return [K.tr(v) for v in out]
        gr=K.gcd(raw0(G)[0],raw0(M)[0]);deg=len(gr)-1
        if fld==h3:
            assert deg==2 and gr==[one,-2*one,one]
            print('full cubic number field: exact r-gcd (r-1)^2 is a forbidden old abscissa')
            continue
        assert deg==3 and len(K.gcd(gr,K.tr([v*(i+1) for i,v in enumerate(gr[1:])])) )==1
        rows=[raw0(v) for v in (fr,s0,s1)];todo=[gr];covered=0
        while todo:
            h=todo.pop()
            if len(h)<=1:continue
            try:
                B=PR([], [one],lambda v:K.invmod(v,h),lambda v,w:K.rem(K.times(v,w),h),K.plus,K.minus)
                def trim(q):return B.tr([K.rem(u,h) for u in q])
                f0,e0,e1=[trim(u) for u in rows];g=B.gcd(B.gcd(f0,e0),e1)
                assert g==[[],[],[one]]
                covered+=len(h)-1
            except BadSplit as exc:
                q,rem=K.quo(h,exc.args[0]);assert not rem;todo.extend([q,exc.args[0]])
        assert covered==3
        print('full quadratic number field: squarefree r-algebra dimension three; exact original scale gcd t^2 on every component; t=0 forbidden')
if __name__=='__main__':main()
