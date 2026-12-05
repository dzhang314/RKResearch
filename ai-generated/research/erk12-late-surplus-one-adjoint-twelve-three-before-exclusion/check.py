"""One variable clock: exact four-event relation, characteristic-zero collision removal, and signed donor tests."""
import itertools,runpy
from functools import lru_cache
from collections import Counter
from math import prod
from pathlib import Path
eleven=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-eleven-multidirty-exclusion/check.py'))
S=eleven['S'];s=eleven['s'];p=s['p'];X=eleven['X'];one=X*0+1;fix=set(range(7));G={7,8,9}
weights=[5*pow(18,-1,p)%p,4*pow(9,-1,p)%p,5*pow(18,-1,p)%p]
def universal():
    a,b,z=S.symbols('a b z');m=2*(-1+2*(a+b)-3*a*b)/(a*b)
    P=lambda x:1-(S.Rational(3,2)+3*m/4)*x+m*x*x
    W=(z-1)*((z-a)*(z-b)-a*b*P(z));H=6*a*b-4*a-4*b+3
    assert not S.factor(W-z*(z-1)*(2*z-1)*H/2)
    F=lambda x:H*x*x*(x-1)**2/4
    xs=[a,b,S.Integer(1)]
    Q=sum(F(x)/P(x)*prod((z-y)/(x-y) for y in xs if y!=x) for x in xs)
    assert not S.factor(F(z)-P(z)*Q+(z-a)*(z-b)*(z-1)*(2*a*b*z+2*a*b-2*a*z-2*b*z+z)/(4*(2*a-1)*(2*b-1)))
@lru_cache(None)
def layouts(w,dirty):
    dirty=set(dirty);out=[]
    for n in (2,3):
        if w in fix and n==3:continue
        for J in itertools.combinations(set(range(12))-{w},n-1):
            M={w,*J}
            if len(M-G)<2 or (dirty&fix)-M:continue
            for d in range(5-n,4):
                for sg in itertools.combinations(G-M,d):
                    if ((dirty&G)-M)-set(sg):continue
                    out.append((tuple(sorted(M)),sg))
    return out
def init():
    return [(a,b,w,z,layouts(w,J)) for J in itertools.combinations(range(1,12),4) if 11 in J
            for w in J for z in set(J)-{w} for a,b in [sorted(set(J)-{w,z})]]
def formula(l,i,j,w,z):
    A,B,W,Z=[l[x] for x in [i,j,w,z]]
    E=Z*(2*A*B-2*W*(A+B)+W*W)+2*A*B*W
    m=-2*W*W+4*W*(A+B)-6*A*B
    return E,(4*A*B*W*W,-W*(6*A*B+3*m),4*m)
def amp(co,x):return (co[2]*x+co[1])*x+co[0]
def main():
    universal();ct=Counter();orders=init()
    for ti,t in enumerate(s['roots']):
        for ui,u in enumerate(s['roots']):
            ell=[*s['fixed'],*s['gauss'](t),1-u*s['half']]
            lm=[int(s['red'](v)[0]) for v in ell];LS=[*ell,s['X']];L=[*[one*i for i in lm],X]
            for i,j,w,z,branches in orders:
                if not branches:ct['no_layout']+=1;continue
                E,co=formula(L,i,j,w,z);assert E
                generic=2 if w==11 else 1
                gm=[*[X-v for v in lm],*[amp(co,L[n]) for n in (i,j,w,z)]]
                need=E.degree()!=generic or (E.degree()>0 and any(E.gcd(g).degree()>0 for g in gm))
                if need:
                    e,rawco=formula(LS,i,j,w,z)
                    assert e and e.degree()==E.degree()
                    exact=[*[s['X']-x for x in ell],*[amp(rawco,LS[n]) for n in (i,j,w,z)]]
                    if any(not h for h in exact):ct['identity_guard']+=1;continue
                    E=s['deflate'](e,[(h,s['red'](h)) for h in exact])
                if E.degree()==0:ct['constant']+=1;continue
                P=[amp(co,y)%E for y in L]
                for M,sg in branches:
                    terms=[weights[n-7]*P[n]*prod(L[n]-L[h] for h in M) for n in sg]
                    g=E.gcd(sum(terms))
                    if len(M)==2:g=g.gcd(sum(v*L[n] for v,n in zip(terms,sg)))
                    assert g.degree()==0;ct['regular_moments']+=1
            for w in [7,8,9,10,11]:
                for i in ([11] if w!=11 else range(1,11)):
                    new=ell[w]*s['half'] if w!=11 else 2*ell[i];v=int(s['red'](new)[0])
                    if v in lm:
                        assert not (new-ell[lm.index(v)]);ct['not_new']+=1;continue
                    L0=[*lm,v];ww=L0[w];l=[c*pow(ww,-1,p)%p for c in L0]
                    for z in set(range(12))-{0,i,w}:
                        d=4*pow(l[z],-1,p)-2
                        P=lambda x:(1-3*(2+d)*pow(4,-1,p)*x+d*x*x)%p
                        for M,sg in layouts(w,tuple(sorted([0,i,w,z]))):
                            if 0 not in M:continue
                            terms=[weights[n-7]*P(l[n])*prod(l[n]-l[h] for h in M) for n in sg]
                            assert sum(terms)%p or (len(M)==2 and sum(v*l[n] for v,n in zip(terms,sg))%p)
                            ct['resonant_moments']+=1
    assert ct['regular_moments']==240495 and ct['resonant_moments']==12775,ct
    print('Universal post-pair cubic, clean primitive and fourth-dirty equation checked exactly.')
    print('All regular twelve-clock strings: 240,495 signed-moment tests coprime after characteristic-zero guard checks.')
    print('Zero second dirty: every one of 12,775 possible signed-moment configurations excludes.')
    print('Any multi-dirty twelve-clock tableau must have four distinct dirty predecessors of its first nonzero clean stage.')
if __name__=='__main__':main()
