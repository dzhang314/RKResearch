"""Fixed, degree-stable places for the pure-s and two-small-factor charts."""
from projection_factors import *
from sympy import isprime

sys.path.insert(0,str(ROOT/'sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-hl-residual'))
from places import spec,stable_common

def check(f,rows,p,h,axis):
    if axis==1:
        swapbase=lambda p:CZ.from_dict({(s,i,z):int(c) for (i,s,z),c in p.to_dict().items()})
        f,rows=swapbase(f),list(map(swapbase,rows))
    else:
        assert axis==0
    df=f.total_degree()
    assert f.degrees()==(df,0,0) and isprime(p)
    z=spec(f,p,1,var=0)
    assert z.degree()==df and z(h)==0 and z.derivative()(h)
    g=stable_common([spec(x,p,h) for x in rows],[x.degrees()[1] for x in rows])
    assert g is not None and g.degree()==0
    print('simple place, factor degree',df,'p and residue',p,h,'stable unit gcd',flush=True)

def main():
    R,(P1,P2,D3,D4),F,G,C,Cs,guards=bivar_factor()
    for f,(p,h) in zip(Cs,[(997,4),(997,448),(1031,719)],strict=True):
        check(f,[P1,P2],p,h,axis=1)
    pure=[g for g in guards if not any(g.degrees()[1:])]
    A=strip(D4.resultant(D3,'s'),pure)
    assert A.degrees()==(160,0,0)
    ff=A.factor()[1]
    assert [(q.total_degree(),n) for q,n in ff]==[(152,1),(4,2)]
    for (f,k),(p,h) in zip(ff,[(1009,620),(997,913)],strict=True):
        check(f,[D3,D4,P1,P2],p,h,axis=0)
    print('HH branches F!=0,C=0 and F*C*G!=0 excluded in characteristic zero',flush=True)
if __name__=='__main__':main()
