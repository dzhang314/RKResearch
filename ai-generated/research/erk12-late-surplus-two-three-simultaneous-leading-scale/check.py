#!/usr/bin/env python3
"""Exact characteristic-zero elimination and two guarded number-field places."""
from pathlib import Path
import importlib.util,flint
def original():
    path=Path(__file__).resolve().parent.parent/'erk12-late-surplus-two-three-no-early-clean-terminal'/'check.py'
    ss=importlib.util.spec_from_file_location('original_early',path)
    mo=importlib.util.module_from_spec(ss);ss.loader.exec_module(mo)
    return mo.ctx,mo.original(True)
def main():
    ctx,dat=original();z,r,t,x=ctx.gens()
    fr,A,Z,M=[ctx.from_dict(dat[k]) for k in ('fr','A','Zq','M')]
    def coeff(f,i,j):
        dd={}
        for key,v in f.to_dict().items():
            if key[i]!=j:continue
            k=list(key);k[i]=0;dd[tuple(k)]=v
        return ctx.from_dict(dd)
    def prim(q):return q//q.content()
    a,b,c=[coeff(A,3,j) for j in (2,1,0)];q0,q1,q2,q3=[coeff(Z,3,j) for j in range(4)]
    g,h=prim(a*a*q0-a*c*q2+b*c*q3),prim(a*a*q1-a*b*q2-a*c*q3+b*b*q3)
    common=g.gcd(h);assert common in (z-2,2-z);g//=common;h//=common
    H=prim(coeff(fr,1,4));assert H.degrees()==(3,0,5,0)
    # In the field H=0 all omitted r-coefficients vanish exactly.
    def curtail(u):
        return sum((coeff(u,1,i)*r**i for i in range(u.degrees()[1]+1) if coeff(u,1,i)%H),ctx.constant(0))
    ff,gg,hh=map(curtail,(fr,g,h));assert [f.degrees()[1] for f in (ff,gg,hh)]==[3,10,9]
    def uni(q):
        dd=q.to_dict();assert all(k[1:]==(0,0,0) for k in dd)
        return flint.fmpz_poly([int(dd.get((i,0,0,0),0)) for i in range(q.degrees()[0]+1)])
    S0=prim(ff.resultant(gg,'r'));S1=prim(ff.resultant(hh,'r'))
    u0,u1=[uni(prim(v.resultant(H,'t'))) for v in [S0,S1]]
    assert (u0.degree(),u1.degree())==(680,660)
    q=prim(u0.gcd(u1));cf,fs=q.factor();back=flint.fmpz_poly([cf])
    for f,e in fs:back*=f**e
    assert back==q and q.degree()==319
    X=flint.fmpz_poly([0,1]);G2=3*X**2-6*X-4
    known=X**180*(X-1)**3*G2**3*(X-3)**20*(3*X-5)**20*(9*X**2-46*X+60)**20*(X-2)**25
    G25,rem=divmod(q,known);assert not rem and G25.degree()==25
    if G25.leading_coefficient()<0:G25=-G25
    assert G25.factor()[1]==[(G25,1)]
    print('two original physical remainders, H=0 true r-degrees (3,10,9); exact scale projections 680/660; full gcd degree 319, remaining fields 2 and 25')
    def modbase(f,p):return flint.nmod_poly([int(a)%p for a in f],p)
    def red(q,p,z0,i,t0=None):
        dd=q.to_dict();a=[0]*(1+int(max(k[i] for k in dd)))
        for k,c0 in dd.items():
            assert k[3]==0 and (i==1 or k[1]==0) and (i==2 or t0 is not None)
            v=int(c0)*pow(z0,int(k[0]),p)
            if i!=2:v*=pow(t0,int(k[2]),p)
            a[k[i]]=(a[k[i]]+v)%p
        return flint.nmod_poly(a,p)
    for field,p,z0,deg,t0 in ((G2,101,7,2,0),(G25,107,96,25,85)):
        hm=modbase(field,p);assert hm.degree()==deg and hm(z0)==0 and hm.derivative()(z0)!=0
        hu=red(H,p,z0,2);ss=[red(v,p,z0,2) for v in (S0,S1)]
        assert hu.degree()==5 and hu.gcd(ss[0]).gcd(ss[1])==flint.nmod_poly([-t0,1],p)
        if deg==2:
            hc=coeff(H,2,0);hc1=coeff(H,2,1)
            # Deflate the forbidden scale t only after specializing z to the exact quadratic field.
            assert not uni(hc)%G2 and not (uni(hc1)-160)%G2
            T=flint.nmod_poly([0,1],p)
            assert hu%T==0 and (hu//T)[0]==160%p and (hu//T).gcd(ss[0]).gcd(ss[1]).degree()==0
            print('quadratic field, z=7 at 101: H/t has exact constant 160, unit leader; no nonzero scale survives')
        else:
            cq=red(M,p,z0,1,t0);assert cq.degree()==85 and cq[85]==29
            # The three lower-degree equations alone all lose their next leaders here, so do NOT infer integrality from them.
            rs=[red(v,p,z0,1,t0) for v in (ff,gg,hh)]
            assert [u.degree() for u in rs]==[2,9,8] and rs[0].gcd(rs[1]).gcd(rs[2]).degree()==0
            print('degree-25 field, z=96 at 107: t=85; original M135 retains r^85 coefficient 29; reduced degrees (2,9,8), gcd 1')
if __name__=='__main__':main()
