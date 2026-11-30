#!/usr/bin/env python3
"""Exact cleared-pencil / joint ideal audit over the complete mod-101 fibers."""
from argparse import ArgumentParser
from ast import literal_eval
import re
from importlib.util import spec_from_file_location, module_from_spec
from itertools import combinations
from pathlib import Path
import sys
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx, nmod_mpoly_ctx, nmod_poly

p=101
def prod(E, xs):
    z=E.one
    for x in xs:z=E.mul(z,x)
    return z

def det(E, a,b,c):
    m,s,v=E.mul,E.add,E.sub
    return s(v(m(a[0],v(m(b[1],c[2]),m(b[2],c[1]))),
               m(a[1],v(m(b[0],c[2]),m(b[2],c[0])))),
           m(a[2],v(m(b[0],c[1]),m(b[1],c[0]))))

def cleared(E,s,z,rear):
    add,sub,mul,k,power=E.add,E.sub,E.mul,E.mk,E.pow
    H=[E.scale(mul(power(s,2),sub(s,E.one)),2),
        E.scale(mul(mul(s,sub(s,k(2))),sub(E.one,E.scale(s,2))),2),
        mul(sub(s,k(2)),power(sub(s,E.one),2))]
    norm=E.eval(H,E.one)
    local=[add(E.one,E.scale(s,i)) for i in range(3)]
    hs=[E.eval(H,x) for x in local]
    x=[sub(z,a) for a in local] if rear else local
    other=[tuple(j for j in range(3) if j!=i) for i in range(3)]
    den=[mul(sub(x[i],x[j]),sub(x[i],x[t])) for i,(j,t) in enumerate(other)]
    D=prod(E,[*den,norm,*hs])
    legs=[[E.scale(power(z,3),-1),E.scale(power(z,2),12),E.scale(z,-30),k(20)],
          [power(z,4),E.scale(power(z,3),-20),E.scale(power(z,2),90),E.scale(z,-140),k(70)]]
    out=[[E.zero]*3 for i in range(3)]
    for i,(j,t) in enumerate(other):
        pref=prod(E,[den[j],den[t],hs[j],hs[t]])
        coeff=[mul(x[j],x[t]),sub(E.zero,add(x[j],x[t])),E.one]
        r=[mul(E.eval(l,x[i]),power(norm,2)) for l in legs]+[power(hs[i],2)]
        for j,v in enumerate(r):
            for d,b in enumerate(coeff):out[j][d]=add(out[j][d],prod(E,[pref,v,b]))
    return D,out

def cleared_rows(E,u,v,z,interpolate=None):
    add,sub,mul=E.add,E.sub,E.mul
    A,a=cleared(E,u,z,False)
    B,b=cleared(E,v,z,True)
    # Independent exact quotient audit of the generic local denominators.
    if interpolate is not None:
        E.inv(A);E.inv(B)
        ar=interpolate(E,u,z,False)
        br=interpolate(E,v,z,True)
        assert a==[[mul(A,c) for c in row] for row in ar]
        assert b==[[mul(B,c) for c in row] for row in br]
    F=[[mul(B,c) for c in row] for row in a]
    R=[[mul(A,c) for c in row] for row in b]
    rows=[[(R[i][j],sub(E.zero,F[i][j])) if i<2 else (F[i][j],sub(E.zero,R[i][j]))
           for j in range(3)] for i in range(3)]
    def mul_aff(a,b):
        a0,a1=a; b0,b1=b
        return [mul(a0,b0),add(mul(a0,b1),mul(a1,b0)),mul(a1,b1)]
    minors=[]
    for i,k in combinations(range(3),2):
        for j,l in combinations(range(3),2):
            aa=mul_aff(rows[i][j],rows[k][l]); bb=mul_aff(rows[i][l],rows[k][j])
            minors.append([sub(a,b) for a,b in zip(aa,bb)])
    return minors

def load(base):
    where=base/'strict-sdirk7-eight-complete'
    sys.path.insert(0,str(where))
    sp=spec_from_file_location('joint_geometry_complete',where/'check-complete.py')
    m=module_from_spec(sp);sys.modules[sp.name]=m;sp.loader.exec_module(m)
    return m

def literal_list(content, name):
    k=content.index('def '+name+' ')
    a=content.index('[',content.index(':=',k))
    d=0
    for i in range(a,len(content)):
        if content[i]=='[':d+=1
        if content[i]==']':
            d-=1
            if d==0:return literal_eval(content[a:i+1])
    raise ValueError('unterminated literal '+name)

def matched_list(content,name):
    k=content.index('def '+name+' ')
    end=content.index('\n\n',k)
    raws=re.findall(r'^  \| [0-2_] => (\[.*\])$',content[k:end],re.M)
    assert len(raws)==4
    return [literal_eval(row) for row in raws]

def same_native_coefficients(base,Q,D,F,H):
    def src(part,file): return (base/('strict-sdirk7-native-aa-'+part)/file).read_text()
    fr=literal_list(src('primary','SDIRKSevenAAPrimaryCoeffData.lean'),'primaryFCoeffs')
    ht=src('secondary-h','SDIRKSevenAASecondaryHData.lean')
    hr=[literal_list(ht,f'hRow{i}') for i in range(34)]
    qt=src('four-sums','SDIRKSevenAAFourFiniteData.lean')
    qr=matched_list(qt,'qCoeffs')
    br=matched_list(qt,'bareCoeffs')
    dr=literal_list(src('secondary-d','SDIRKSevenAASecondaryDData.lean'),'secondaryDCoeffs')
    def z_table(rows):
        return {(i,0,k):a for i,r in enumerate(rows) for k,a in enumerate(r) if a}
    def w_table(rows):
        return {(i,j,k):a for j,t in enumerate(rows) for i,r in enumerate(t) for k,a in enumerate(r) if a}
    for literal,exact in ((z_table(fr),F),(z_table(hr),H),(w_table(qr),Q)):
        assert literal==exact.to_dict()
    dt=w_table(dr); dd=D.to_dict()
    # The primitive Legendre contact may differ from the literal
    # integral tape by content. Reject any nonunit scale mod 101.
    assert dt.keys()==dd.keys()
    ix=next(iter(dt)); a,b=dt[ix],int(dd[ix])
    assert a%p and b%p and all(int(dd[k])*a==c*b for k,c in dt.items())
    print('Literal F,H,Q checked over Z; using the actual 4Bare and D tapes (not the old deflation R)',flush=True)
    return w_table(qr),w_table(br),dt,z_table(fr),z_table(hr)


def run(base):
    old=load(base)
    from geometry import field_coefficients, Quadratic, interpolate, ALL_DEGREES, JOINT_DEGREES
    Q,_old_deflation,D,F,H=old.projection()
    literal=same_native_coefficients(base,Q,D,F,H)
    mod=nmod_mpoly_ctx.get(('s','w','z'),p,ordering='lex')
    q,r,d,f,h=[mod.from_dict(A) for A in literal]
    fixed=f.resultant(h,'z')
    assert fixed.degrees()==(1818,0,0)
    tt=fixed.to_dict(); P=lambda c:nmod_poly(c,p)
    S=P([0,1]); G=S**40*(S-1)**6*(S-3)**10*(S-4)**5
    T,rr=divmod(P([int(tt.get((i,0,0),0)) for i in range(1819)]),G)
    assert not rr and T.degree()==1757
    lc,fs=T.factor()
    pols=sorted((f for f,e in fs),key=lambda a:(a.degree(),tuple(int(x) for x in a.coeffs())))
    assert all(e==1 for f,e in fs) and [a.degree() for a in pols]==ALL_DEGREES
    check=P([int(lc)])
    for fac in pols:check*=fac
    assert check==T
    qtop=[0]*7
    for (i,j,k),c in q.terms():
        if j==3:
            assert i==0
            qtop[k]=int(c)
    hits=[];lc_fail=[]; pairs={(a,b) for a in range(3) for b in range(3)}
    for ix,fac in enumerate(pols):
        n=fac.degree()
        m=fmpz_mod_poly_ctx(p)([int(c) for c in fac.coeffs()])
        assert m.is_irreducible()
        K=fq_default_ctx(modulus=m,fq_type='FQ_NMOD',check_modulus=False)
        E=fq_default_poly_ctx(K); S=K.gen()
        F,H=[field_coefficients(E,t,2) for t in (f,h)]
        assert (F.degree(),H.degree())==(30,92)
        top=E([K(c) for c in qtop]); topgcd=F.gcd(top)
        if not topgcd.is_one():lc_fail.append((ix,n,topgcd.degree()))
        Zpoly,U,V=F.xgcd(H)
        assert Zpoly.is_monic() and Zpoly.degree()==1
        assert U*F+V*H==Zpoly # exact Z-ideal identity, not root overlap
        Z=-Zpoly[0]
        assert top(Z)!=K.zero()
        q_,r_,d_=[field_coefficients(E,t,1,Z) for t in (q,r,d)]
        assert q_.degree()==3
        # The same fixed chosen determinant becomes a polynomial in the
        # formal W, via the literal quadratic algebra over the polynomial ring.
        T=E([K.zero(),K.one()]); SP=E([S]); ZP=E([Z])
        Q2=Quadratic(E,SP,T)
        mrows=cleared_rows(Q2,(E.zero(),E.one()),(SP,-E.one()),Q2.lift(ZP))
        x,y=det(Q2,*mrows[:3])
        norm=x*x+SP*x*y+T*y*y
        for a,b in sorted(pairs):
            hmod=(r_+a*d_+b*norm)%q_
            g_,u_,v_=q_.xgcd(hmod)
            if g_.is_one():
                assert (v_*hmod)%q_==E.one()
            else:pairs.remove((a,b))
        G,a,b=q_.xgcd(r_)
        Wpoly,c,e=G.xgcd(d_)
        assert (c*a)*q_+(c*b)*r_+e*d_==Wpoly # exact 3-way identity
        if Wpoly.is_one():
            print(f'{ix}: deg S {n}, W ideal unit directly',flush=True)
            continue
        assert Wpoly.degree()==1 and Wpoly.is_monic()
        W=-Wpoly[0];K2=Quadratic(K,S,W)
        U=(K.zero(),K.one());V=(S,-K.one())
        assert K2.mul(U,V)==K2.lift(W)
        rows=cleared_rows(K2,U,V,K2.lift(Z),interpolate)
        units=[]
        for i,j,k in combinations(range(9),3):
            D=det(K2,rows[i],rows[j],rows[k]);a,b=D
            mnorm=a*a+S*a*b+W*b*b
            if mnorm!=K.zero():
                iv=K2.inv(D)
                assert K2.mul(D,iv)==K2.one
                units.append((i,j,k))
        assert units and units[0]==(0,1,2) and norm(W)!=K.zero()
        print(f'{ix}: deg S {n}, whole quadratic U/V algebra, minor {units[0]} unit '
              f'({len(units)}/84 candidate triples), split={(S*S-4*W).is_square()}',flush=True)
        hits.append(n)
    assert sorted(hits)==JOINT_DEGREES
    assert not lc_fail
    assert (0,1) in pairs
    print('complete cleared unit-ideal check; Q top unit on every larger F-only fiber',flush=True)
    print('common single cubic-quotient unit pairs in 4Bare + a D + b Norm:',sorted(pairs),flush=True)
    return lc_fail

if __name__=='__main__':
    p0=ArgumentParser(); p0.add_argument('research',type=Path); a=p0.parse_args()
    run(a.research.resolve())
