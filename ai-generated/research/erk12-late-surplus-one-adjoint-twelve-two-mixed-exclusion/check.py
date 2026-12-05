"""One free abscissa; two mixed labels allow exact recovery of the projective defect quadratic."""
import runpy,itertools
from collections import Counter
from pathlib import Path
A=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-eleven-multidirty-exclusion/check.py'))
s=A['s'];p=s['p'];X=A['X'];one=0*X+1
def amp(C,y):return (C[2]*y+C[1])*y+C[0]
def clean(C,y):return (3*C[2]*y+4*C[1])*y+6*C[0]
def seed(C,xx):
    a,b,c=xx;P,Q,H=C
    return 2*(a+b+c)*P*P*H+(a*b+b*c+c*a)*P*Q*H-2*a*b*c*P*H*H+a*b*c*Q*Q*H+P*P*Q
def modfit(nodes,alpha,beta):
    rows=[[sum(w*(g-alpha)*(g-beta)*g**(i+j) for w,g in zip((5,8,5),nodes)) for j in range(3)] for i in (0,1)]
    return s['cross'](*rows)
def main():
    ct=Counter();gset={7,8,9};mset=sorted(set(range(12))-gset)
    for t in s['roots']:
        for u in s['roots']:
            ell=[*s['fixed'],*s['gauss'](t),1-u*s['half']];base=[int(s['red'](x)[0]) for x in ell]
            assert len(set(base))==11;L=[*[one*c for c in base],X];LE=[*ell,s['X']]
            for mix in itertools.combinations(mset,2):
                M=set(mix);onevar=11 in M
                # All three Gauss and both mixed labels are genuinely dirty transfer labels.
                forced=sorted(gset|M);D=sorted(gset|M|{10,11})
                C=modfit([L[n] for n in sorted(gset)],*[L[j] for j in mix])
                CE=None
                def exact_co():
                    nonlocal CE
                    if CE is None:CE=modfit([LE[n] for n in sorted(gset)],*[LE[j] for j in mix])
                    return CE
                for w in set(range(1,12))-gset:
                    ct['clean']+=1;dd=[i for i in D if i!=w or i in M]
                    B=clean(C,L[w]);bound=2*int(onevar)+2*int(w==11)
                    if B.degree()!=bound:
                        BE=clean(exact_co(),LE[w])
                        assert B.degree()==BE.degree(),('drop',mix,w,B,BE)
                    assert B
                    if B.degree()==0:ct['never_clean']+=1;continue
                    guards=[*[X-b for b in base],C[0],*[amp(C,L[n]) for n in forced]]
                    if any(B.gcd(q).degree()>0 for q in guards):
                        P=exact_co();ex=[*[s['X']-c for c in ell],P[0],*[amp(P,LE[n]) for n in forced]]
                        if any(not e for e in ex):ct['forbidden_family']+=1;continue
                        B=s['deflate'](clean(P,LE[w]),[(e,s['red'](e)) for e in ex])
                    if B.degree()==0:ct['no_admissible_clean']+=1;continue
                    V=[a%B for a in L];pco=[a%B for a in C]
                    for J in itertools.combinations(dd,3):
                        if 11 not in (*J,w):continue # the eleven-clock exclusion needed only these four known labels
                        assert B.gcd(seed(pco,[V[j] for j in J])).degree()==0
                        ct['fourth_seed']+=1
    assert ct==dict(clean=7200,never_clean=4925,fourth_seed=28350),ct
    print('7,200 mixed-pair and first-clean choices: 4,925 give nonzero constant clean equations.')
    print('The remaining 28,350 three-dirty-prefix and first-clean systems all have gcd one with the fourth-dirty determinant.')
    print('With twelve abscissae, a multidirty tableau on the stated minimal-donor chart must have exactly three mixed labels.')
if __name__=='__main__':main()
