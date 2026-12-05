"""Original-row exclusion when the sixth purely dirty label is the known half."""
import runpy,itertools
from collections import Counter
from math import prod
from pathlib import Path
q=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-thirteen-five-dirty-exclusion/check.py'))
u=q['up'];s=u['s'];R,a,b,k,G,P=[u[x] for x in ('R','a','b','k','G','P')];spec=u['spec'];p=u['p'];X=q['X'];one=q['one'];L=[*G,a,b,k]
def four(xs,d,I):
    return sum((-1)**j*I[j]*prod(h for r,h in enumerate(d) if r!=j)*
               s['vdm']([y for r,y in enumerate(xs) if r!=j]) for j in range(4))
def main():
    D=[(P[2]*x+P[1])*x+P[0] for x in L]
    I=[x*x*(P[0]*u['rat'](2)+P[1]*x*u['rat'](3)+P[2]*x*x*u['rat'](4)) for x in L]
    guard=[a-b,*[z-g for z in (a,b) for g in [*G,k]]];ag=[a,*[a-g for g in [*G,k]]]
    C=6*P[0]+4*P[1]*a+3*P[2]*a*a;cm=spec(C,1);C0=q['co_in_b'](cm)
    assert C.degrees()[1]==cm.degrees()[1]==2
    Ns={};ht={};fts={};obs=Counter()
    def projected(Z,case):
        m=spec(Z,case);assert m.degrees()[1]==Z.degrees()[1]
        return u['poly'](cm.resultant(m,1))
    for J in itertools.permutations(range(6),3):
        xx=[L[j] for j in J]
        Ns[J]=u['crop'](s['inlet'](*xx,*[D[j] for j in J]),guard)
    for J in itertools.combinations(range(6),3):
        xx=[L[j] for j in J];s1=sum(xx);s2=xx[0]*xx[1]+xx[1]*xx[2]+xx[2]*xx[0];s3=prod(xx)
        H=6*(P[0]*s2+s3*P[1])+4*(-P[0]*s1+s3*P[2])*a+3*P[0]*a*a
        exact=u['quadratic_resultant'](C,H)
        ht[J]=(H,exact,u['crop'](exact,ag),u['u']['gates'](P,xx)[1])
    for B in itertools.combinations(range(6),4):
        mat=u['crop'](four([L[j] for j in B],[D[j] for j in B],[I[j] for j in B]),guard)
        exact=u['quadratic_resultant'](C,mat);fts[B]=(mat,exact,u['crop'](exact,ag))
    for ih,kv in enumerate(u['halfmod']):
        nr={J:projected(N,kv) for J,N in Ns.items()}
        def get(Z,exact,crop):
            r=projected(Z,kv);assert u['poly'](spec(exact,kv))==r
            f=u['poly'](spec(crop,kv))
            if f.degree()!=crop.degrees()[0]:u['u']['exact_top'](crop,f.degree(),u['half'][ih])
            return f
        g4={J:projected(z[-1],kv) for J,z in ht.items()}
        m4={B:get(*dat) for B,dat in fts.items()}
        for J,(H,exact,cp,_) in ht.items():
            h=get(H,exact,cp);hs=q['co_in_b'](spec(H,kv))
            for In in itertools.permutations(J):
                E=h.gcd(nr[In])
                if In[2]!=3:
                    assert E.degree()==0;obs['wrong_third']+=1
                else:
                    assert E.degree() in (6,8,12) and E.gcd(E.derivative()).degree()==0
                    n,m,l=C0;assert l.gcd(E).degree()==0
                    den=one;U,V=hs[-1],hs[-2]
                    for f in reversed(hs[:-2]):
                        den=den*l%E;U,V=(l*V-m*U)%E,(den*f-n*U)%E
                    d,inverse,_=U.xgcd(E);assert d==one;B=-V*inverse%E
                    def sub(f):return sum(int(c)*X**i*B**j for (i,j),c in spec(f,kv).to_dict().items())%E
                    assert not sub(C) and not sub(H);pp=[sub(f) for f in P];xx=[sub(y) for y in L];th,sg,aa=[xx[j] for j in In]
                    pr=th*sg%E;w1=(-pp[0]*(th+sg)-pr*pp[1])%E;w2=(pp[0]-pr*pp[2])%E
                    co=[-aa*w1,w1-aa*w2,w2]
                    iw=lambda y:sum(co[j]*y**(j+2)*pow(j+2,-1,p) for j in range(3))%E
                    amp=lambda y:((pp[2]*y+pp[1])*y+pp[0])%E
                    assert E.gcd(iw(B)).degree()==0;obs['nextclean']+=1
                    for d in set(range(6))-set(J):
                        x4=[xx[j] for j in [*In,d]]
                        z=four(x4,[amp(y) for y in x4],[iw(y) for y in x4])
                        assert E.gcd(z).degree()==0;obs['nextdirty']+=1
                for d in set(range(6))-set(J):
                    z=m4[tuple(sorted([*J,d]))].gcd(nr[In]).gcd(g4[J])
                    assert z.degree()==0;obs['fourdirty']+=1
    assert obs==dict(wrong_third=2500,nextclean=500,nextdirty=1500,fourdirty=9000)
    print('All 25 actual half ratios: 9,000 original fourth-dirty cases and 2,500 wrong third-label cases excluded.')
    print('Remaining 500 projected systems have both clock integrality guards; 500 next-clean and 1,500 next-dirty gcds are one.')
    print('The known half cannot be the extra purely dirty label in the six-dirty chart.')
if __name__=='__main__':main()
