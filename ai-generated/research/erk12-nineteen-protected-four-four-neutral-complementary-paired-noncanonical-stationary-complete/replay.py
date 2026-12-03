"""The fixed stationary first-score projection and the two actual q readings."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
    "erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete"))
from lobatto import K,roots,monic,ev,J,orbits
def run(perm):
    a,q,c,d,e=[roots[i] for i in perm];hon=dict(H=q,C=c,D=d,E=e)
    s={j:1-pt for j,pt in hon.items()};u=s['C'];t=s['H'];D=s['D'];E=s['E']
    nd=[K(0),*roots,K(1)]
    def card(i,n):
        p=monic(j for j in n if j!=i);return [v/ev(p,i) for v in p]
    L={j:card(pt,nd) for j,pt in hon.items()}
    b={j:J(p,K(1)) for j,p in L.items()}
    F=monic(nd[:-1]);Fa=monic(j for j in nd if j!=a and j!=1)
    G=lambda x:J(F,x)
    kt={j:(J(Fa,i)-G(i)*J(Fa,a)/G(a))/ev(Fa,a) for j,i in hon.items()}
    h={j:-b[j]*s[j]**2 for j in 'DE'}
    m=-sum(h[j]*kt[j]*ev(card(t,[K(0),u,t]),s[j]) for j in 'DE')
    h['C']=-sum(h[j]*kt[j]*ev(card(u,[K(0),u,t]),s[j]) for j in 'DE')/kt['C']
    assert h['C'] and m and all(kt.values())
    gC=(b['C']*u**2/h['C']+1)/2
    sH=m/kt['H'];bH=b['H']/sH
    assert gC
    def sel(js):
        return {j:(-ev(card(s[j],[K(0)]+[s[i] for i in js]),t) if j in js else K(0)) for j in 'CDE'}
    z6=sel('CDE');z7=sel('DE')
    def input(Z):
        return {j:Z[j]/h[j] for j in 'CDE'}|dict(H=1/sH)
    g6=input(z6);g7=input(z7)
    def f6(j):
        pt=hon[j]
        return sum(g6[i]*(J(p,pt)-G(pt)*J(p,a)/G(a)) for i,p in L.items())
    c6=f6('C');h6=f6('H');assert c6 and h6
    VCR=h['C']*c6
    cal=G(q)*(q-a)/(G(c)*(c-a))
    h7=sum(g7[i]*(J(p,q)-G(q)*(J(p,a)*(q-c)/(G(a)*(a-c))+J(p,c)*(q-a)/(G(c)*(c-a)))) for i,p in L.items())
    VHR=sH*(h7+cal*c6)
    AHC=(sH*h6-VHR)/z6['C']
    assert AHC
    gH=(gC*u*u)/(4*t*AHC)
    mu=2*gH-bH*t*t;lam=1-mu
    residual=-gH*t*t/4+gC*u*VCR+gH*t*VHR-lam*t*t/8
    assert residual,(perm,'weighted second residual')
    print('PASS',''.join(map(str,perm)),'nonzero first advances, nonzero C defect, nonzero weighted second residual',flush=True)
if __name__=='__main__':
    for perm in orbits():run(perm)
