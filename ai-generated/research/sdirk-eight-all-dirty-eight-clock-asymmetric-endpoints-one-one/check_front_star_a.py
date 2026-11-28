#!/usr/bin/env python3
"""Exact replay of the front-star D/S (1,1) visible-endpoint exclusion."""
from star_core import *

def run():
    for lr in ('A2','A3','S'):
        eq,pp,gu,gs=setup(lr)
        gh=[p for p in gs if deg(p)[1]==0]
        H0=None
        for p in pp:
            if not deg(p)[1]:
                q=hp(strip(p,gh));H0=q if H0 is None else H0.gcd(q)
        if lr=='A3':
            assert H0 is None
            E=hp(strip(pp[0].resultant(pp[3],'d'),gh))
            F=hp(strip(pp[0].resultant(pp[4],'d'),gh))
            assert (E.degree(),F.degree())==(68,113)
            H0=E.gcd(F)
        else:
            q=fmpq_poly([-4,-16,16,-6,1])
            assert H0==q*(fmpq_poly([-1,1]) if lr=='A2' else 1)
        exp={'A2':[(1,1),(4,1)],'A3':[(1,1),(2,1)],'S':[(4,1)]}
        ff=H0.factor()[1]
        assert sorted((f.degree(),e) for f,e in ff)==exp[lr]
        for f,e in ff:
            s=symbols('s');K=QQ.alg_field_from_poly(Poly(sum(s**i*QQ.to_sympy(QQ.convert(f[i]))
                     for i in range(len(f))),s,domain=QQ))
            R,x=ring('x',K);eta=K.unit
            pw=[eta**i for i in range(1+max(deg(P)[0] for P in (*pp,*gs)))]
            def at_h(P):
                dd={}
                for (i,j,k),a in P.to_dict().items():
                    assert k==0
                    dd[j,]=dd.get((j,),K.zero)+K.convert(QQ.convert(a))*pw[i]
                return R.from_dict({I:a for I,a in dd.items() if a})
            G=R.zero
            for P in sorted(pp,key=lambda p:deg(p)[1]):G=G.gcd(at_h(P))
            guard=6 if lr=='A3' else (13 if lr=='A2' and f.degree()==1 else None)
            if guard is None:assert G.degree()==0
            else:assert G.degree()==1 and G.gcd(at_h(gs[guard])).degree()==1
            print('front star, rear',lr,'h field',f.degree(),
                  ('unit d gcd' if guard is None else ('forbidden true d guard '+str(guard))),flush=True)
    print('all front-star D/S (1,1) with rear seeing the front endpoint excluded')
if __name__=='__main__':run()
