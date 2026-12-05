"""A new one-step source excludes the last mixed-clock pairs in the five-dirty case."""
import runpy,itertools
from collections import Counter
from pathlib import Path
from flint import nmod_poly
up=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-thirteen-three-dirty-first-clean/check.py'))
s=up['s'];p=up['p'];R,a,b,P,L,D,G=[up[x] for x in ('R','a','b','P','L','D','G')]
spec=up['spec'];X=nmod_poly([0,1],p);one=X*0+1
def co_in_b(f):
    q=f.to_dict();m,n=f.degrees()
    return [nmod_poly([int(q.get((i,j),0)) for i in range(m+1)],p) for j in range(n+1)]
def sub(x,F,B):
    f=spec(x,1)
    return sum(int(c)*X**i*B**j for (i,j),c in f.to_dict().items())%F
def main():
    ct=Counter()
    for i,j in itertools.permutations([0,1,2,4],2):
        J=(i,j,3);xx=[L[h] for h in J];theta,sigma,aw=xx;assert aw==a
        s1=sum(xx);s2=theta*sigma+sigma*a+a*theta;s3=theta*sigma*a
        C=6*P[0]+4*P[1]*a+3*P[2]*a*a
        H=6*(P[0]*s2+s3*P[1])+4*(-P[0]*s1+s3*P[2])*a+3*P[0]*a*a
        N=up['crop'](s['inlet'](*xx,*[D[j] for j in J]),[a-b,*[z-g for z in (a,b) for g in G]])
        proj=up['crop'](up['sylvester'](C,H),[a,*[a-g for g in G]])
        h=up['poly'](spec(proj,1));assert h.degree()==proj.degrees()[0]
        mm,nn,hh=[spec(v,1) for v in (C,N,H)]
        assert mm.degrees()[1]==C.degrees()[1] and nn.degrees()[1]==N.degrees()[1] and hh.degrees()[1]==H.degrees()[1]
        E=h.gcd(up['poly'](mm.resultant(nn,1)))
        assert E.degree()==(12 if 4 in J else 6) and E.gcd(E.derivative()).degree()==0
        # a is integral by the unit-leading exact projection above; b is integral because
        # the leading b-coefficient of C remains a unit at every residual a.
        n,m,l=co_in_b(mm);assert l.gcd(E).degree()==0
        hs=co_in_b(hh);U,V=hs[-1],hs[-2];den=one
        for f in reversed(hs[:-2]):
            den=den*l%E;U,V=(l*V-m*U)%E,(den*f-n*U)%E
        g,inv,_=U.xgcd(E);assert g==one
        B=-V*inv%E
        assert not sub(C,E,B) and not sub(H,E,B)
        pp=[sub(v,E,B) for v in P];labs=[sub(v,E,B) for v in L]
        th,sg,aa=[labs[j] for j in J];pr=th*sg%E
        A=(-pp[0]*(th+sg)-pr*pp[1])%E;Z=(pp[0]-pr*pp[2])%E
        co=[-aa*A,A-aa*Z,Z]
        I=lambda x:sum(co[j]*x**(j+2)*pow(j+2,-1,p) for j in range(3))%E
        amp=lambda x:((pp[2]*x+pp[1])*x+pp[0])%E
        assert E.gcd(I(B)).degree()==0;ct['other_mixed']+=1
        for kv in up['halfmod']:
            assert E.gcd(I(kv*one)).degree()==0;ct['half']+=1
        for k in set(range(5))-set(J):
            xs=[labs[h] for h in [*J,k]];mat=one*0
            for m,x in enumerate(xs):
                ys=[y for j,y in enumerate(xs) if j!=m];det=one
                for y in ys:det=det*amp(y)%E
                for j in range(3):
                    for z in range(j):det=det*(ys[j]-ys[z])%E
                mat=(mat+(-1)**m*I(x)*det)%E
            assert E.gcd(mat).degree()==0;ct['new_dirty']+=1
    assert ct==dict(other_mixed=12,half=300,new_dirty=24)
    print('All 12 original first-three orders: integer leading guards for both unknown clocks and a unique reduced second mixed clock.')
    print('All 24 next-dirty determinants, 12 other-mixed clean gate tests, and 300 half-clean gate tests are coprime.')
    print('No possible next physical clock/status cell. Five dirty labels are excluded on this chart.')
if __name__=='__main__':main()
