"""A first-clean identity valid over any characteristic-zero field and an exact eleven-clock original-tableau census."""
import runpy,itertools
from collections import Counter
from math import prod
from pathlib import Path
import sympy as S
from flint import nmod_poly
older=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-thirteen-five-dirty-finite/check.py'))
s=older['src'];p=s['p'];inv=lambda v:pow(int(v)%p,-1,p);X=nmod_poly([0,1],p);one=X*0+1
def symbolic():
    a,b,c,z=S.symbols('a b c z');h=lambda x,y:6*x*y-4*(x+y)+3
    den=a*b*c;m=2*(3-4*(a+b+c)+6*(a*b+b*c+a*c)-9*den)
    P=lambda x:4*den-(6*den+3*m)*x+4*m*x*x
    for x,y,v in ((a,b,c),(b,c,a),(c,a,b)):
        assert not S.expand(P(x)+2*x*h(x,y)*h(x,v))
    n=s['inlet'](a,b,c,*map(P,(a,b,c)))
    f=96*a*a*b*b*c*(a-b)**2*(a-c)*(b-c)*(c-1)*h(a,b)**2*h(a,c)*h(b,c)
    assert not S.expand(n-f)
    v=(4*a-3)/(6*a-4);Q=lambda x:1-(S.Rational(3,2)+3*z/4)*x+z*x*x
    K=6*a*a-8*a+3;M=4*z*a*a-3*z*a-6*a+4
    assert not S.factor(s['inlet'](a,0,v,*map(Q,(a,0,v)))-3*a*a*(2*a-1)*(4*a-3)*K*M/(16*(3*a-2)**3))
    assert not S.factor(s['inlet'](a,v,0,*map(Q,(a,v,0)))-3*a*(4*a-3)*K**2*M**2/(128*(3*a-2)**5))
    print('Universal first-clean identity and both zero-dirty exceptions checked as polynomial identities.')
def fourth_seed(xx,P):
    t=sum(xx);u=xx[0]*xx[1]+xx[1]*xx[2]+xx[2]*xx[0];v=prod(xx)
    return 2*t*P[2]+u*P[1]*P[2]-2*v*P[2]**2+v*(P[1]**2)*P[2]+P[1]
def four_at(xs,d,I):
    return sum((-1)**j*I[j]*prod(x for k,x in enumerate(d) if k!=j)*s['vdm']([x for k,x in enumerate(xs) if k!=j]) for j in range(4))
def main():
    symbolic();ct=Counter();rm=s['rat'];rx=s['X'];p1=-rm(3,2)-rm(3,4)*rx;exactP=[s['R'].one,p1,rx]
    P=[one,-3*inv(2)-3*inv(4)*X,X]
    for ti,t in enumerate(s['roots']):
        for ui,u in enumerate(s['roots']):
            orig=[*s['fixed'],*s['gauss'](t),1-u*s['half']];om=[int(s['red'](v)[0]) for v in orig]
            assert len(set(om))==11
            for wi in range(1,11):
                # Normalize the first nonzero clean w to one.
                rows=[v.exquo(orig[wi]) for v in orig];L=[int(s['red'](v)[0]) for v in rows]
                assert L[0]==0 and L[wi]==1 and len(set(L))==11
                amp=[1+P[1]*y+P[2]*y*y for y in L]
                for J in itertools.combinations(range(11),3):
                    xx=[L[j] for j in J];seed=fourth_seed(xx,P);assert seed.degree()==(3 if 0 not in J else 2)
                    if any(seed.gcd(amp[j]).degree()>0 for j in J):
                        vals=[rows[j] for j in J];e=fourth_seed(vals,exactP)
                        g=[1+p1*v+rx*v*v for v in vals]
                        seed=s['deflate'](e,[(v,s['red'](v)) for v in g]);ct['exact_guard_cases']+=1
                    for O in itertools.permutations(J):
                        if O[0]==0:continue
                        assert seed.gcd(s['inlet'](*[L[j] for j in O],*[amp[j] for j in O])).degree()==0
                        ct['fourth_before']+=1
                # With exactly three dirty precursors w is the third. First handle two nonzero companions.
                for i,j in itertools.permutations(set(range(1,11))-{wi},2):
                    a,b=L[i],L[j];m=2*(3-4*(a+b+1)+6*(a*b+a+b)-9*a*b)*inv(a*b)%p
                    co=[1,(-3*inv(2)-3*m*inv(4))%p,m];am=lambda z:((co[2]*z+co[1])*z+1)%p
                    if not all(map(am,(a,b,1))):
                        ae,be=rows[i],rows[j];q=2*(3-4*(ae+be+1)+6*(ae*be+ae+be)-9*ae*be)
                        ly=rm(1,1)*q.exquo(ae*be);A=lambda z:1+(-rm(3,2)-rm(3,4)*ly)*z+ly*z*z
                        assert any(not A(y) for y in (ae,be,s['R'].one));ct['exact_dirty_zero']+=1
                        continue
                    r1=-a-b-a*b*co[1];r2=1-a*b*co[2];cw=(-r1,r1-r2,r2)
                    I=lambda z:sum(x*pow(z,h+2,p)*inv(h+2) for h,x in enumerate(cw))%p
                    for di,z in enumerate(L):
                        if di not in (0,wi):assert I(z);ct['next_clean']+=1
                        if di not in (i,j,wi):
                            xs=[a,b,1,z];assert four_at(xs,[am(v) for v in xs],[I(v) for v in xs])%p
                            ct['next_dirty']+=1
                    ct['nonzero_companions']+=1
                # Exceptional second dirty zero requires the half of w to be a label.
                if inv(2) not in L:continue
                idx=L.index(inv(2));assert wi in (1,ti+2) and idx==(6 if wi==1 else 8)
                ct['resonant_clock_choices']+=1
                for zi,z in enumerate(L):
                    if zi in (0,wi,idx):continue
                    m=(4*inv(z)-2)%p
                    am=lambda v:(1-3*(2+m)*inv(4)*v+m*v*v)%p
                    for yi in set(range(11))-{0,wi}:
                        mixed={0,wi,yi}
                        for n in (2,3):
                            for sg in itertools.combinations(set((7,8,9))-mixed,n):
                                dirty={0,wi,idx,zi,*sg}
                                if dirty & (set((7,8,9))-mixed-set(sg)):continue
                                if (set(range(7))&dirty)-mixed:continue
                                weights=[5*inv(18),4*inv(9),5*inv(18)]
                                assert sum(weights[j-7]*am(L[j])*L[j]*(L[j]-1)*(L[j]-L[yi]) for j in sg)%p
                                ct['mixed_moments']+=1
    assert ct['fourth_before']==225000 and ct['nonzero_companions']==17200 and ct['exact_dirty_zero']==800
    assert ct['next_clean']==154800 and ct['next_dirty']==137600 and ct['resonant_clock_choices']==50 and ct['mixed_moments']==1975,ct
    print('225,000 four-dirty-before-clean tests, with exact candidate-specific characteristic-zero guard division where needed.')
    print('17,200 genuine nonzero predecessor pairs: 154,800 next-clean and 137,600 next-dirty gates; 800 other pairs impossible by exact zero amplitude.')
    print('Only 50 half/origin/whole initial chronologies remain. Every one of 1,975 possible signed-moment configurations excludes.')
    print('Eleven known clocks, minimal interior donor: no multi-dirty forward defect.')
if __name__=='__main__':main()
