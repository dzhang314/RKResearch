"""Exact generic collision divisions, specialized at every actual algebraic half ratio."""
import runpy,itertools
from collections import Counter
from pathlib import Path
from sympy.polys.rings import ring
v=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-thirteen-five-dirty-finite/check.py'))
s=v['src'];p=s['p'];K=v['K'];F=v['F'];R,a,b,k=ring('a,b,k',K);rt=R(K.unit)
rp=int(s['red'](s['rt15'])[0]);assert rp*rp%p==15
half=[(1-u*s['half']).exquo(t) for t,u in itertools.product(s['roots'],repeat=2)]
halfmod=[int(s['red'](h)[0]) for h in half]
rat=lambda n:R(K(v['S'].QQ(1,n)))
G=[(1+j*rt*rat(5))*rat(2) for j in (-1,0,1)]
def spec(f,h):
    d={}
    for (i,j,l),c in f.items():
        z=0
        for n in c.to_list():z=(z*rp+int(n.numerator)*pow(int(n.denominator)%p,-1,p))%p
        d[i,j]=(d.get((i,j),0)+pow(h,l,p)*z)%p
    return F.from_dict(d)
def exact_top(f,i0,h):
    ss=s['R']; rr=s['rt15'];out={}
    for (i,j,l),c in f.items():
        if i+j<=i0:continue
        z=ss(0)
        for n in c.to_list():z=z*rr+s['rat'](int(n.numerator),int(n.denominator))
        out[i,j]=out.get((i,j),ss(0))+z*(h**l if l else 1)
    assert not any(out.values())
def gates(P,xx):
    s1=sum(xx);s2=xx[0]*xx[1]+xx[1]*xx[2]+xx[2]*xx[0];s3=xx[0]*xx[1]*xx[2]
    P0,P1,P2=P;Q0=P0*s2+s3*P1;Q1=-P0*s1+s3*P2;Q2=P0
    A,B,C=3*P2,4*P1,6*P0;D,E,F0=3*Q2,4*Q1,6*Q0
    return (A*F0-C*D)**2-(A*E-B*D)*(B*F0-C*E),2*s1*P0**2*P2+s2*P0*P1*P2-2*s3*P0*P2**2+s3*P1**2*P2+P0**2*P1
def main():
    cnt=Counter();caps=[Counter(),Counter()]
    for role,other in enumerate((b,k)):
        rows=[[rat(j+i+3)-(a+other)*rat(j+i+2)+a*other*rat(j+i+1) for j in range(3)] for i in (0,1)]
        P=s['cross'](*rows);L=[*G,a,b,k];amps=[(P[2]*x+P[1])*x+P[0] for x in L]
        guards=[a-b,*[z-g for z in (a,b) for g in [*G,k]]]
        for J in itertools.permutations(range(6),3):
            xx=[L[j] for j in J];N=s['inlet'](*xx,*[amps[j] for j in J]);assert N
            for d in guards:
                while True:
                    f,r=N.div(d)
                    if r:break
                    N=f;cnt['divisions']+=1
            h1,h2=gates(P,xx);obj=[N,h1,h2];deg=[max(i+j for i,j,l in h) for h in obj]
            for c,hm in enumerate(halfmod):
                M,H,D=rr=[spec(f,hm) for f in obj];d=[f.total_degree() for f in rr]
                for j in range(3):
                    if d[j]!=deg[j]:exact_top(obj[j],d[j],half[c]);cnt['checked_leading_strata']+=1
                assert M.gcd(H).total_degree()==0 and M.gcd(D).total_degree()==0
                cnt['gcd']+=2;caps[role][c]+=d[0]*(d[1]+d[2])
        print(('Pure-dirty half','Mixed half')[role]+': 6,000 coprime pairs; maximum Bezout sum per fixed (t,u): '+str(max(caps[role].values()))+'.',flush=True)
    print('Exact symbolic collision divisions:',cnt['divisions'],'; exceptional leading slots checked exactly:',cnt['checked_leading_strata'])
    assert cnt['gcd']==12000
if __name__=='__main__':main()
