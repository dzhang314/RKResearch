"""Fixed homogeneous slope/decoder system when the exterior is original 17."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
    "erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete"))
from lobatto import K,roots,monic,ev,J,orbits
def run(perm):
    a,q,c,d,e=[roots[i] for i in perm];hon=dict(H=q,C=c,D=d,E=e)
    s={j:1-v for j,v in hon.items()};u=s['C'];t=s['H'];y=s['D'];x=s['E']
    s['R']=t
    nd=[K(0),*roots,K(1)]
    def card(i,n):
        f=monic(j for j in n if j!=i);return [v/ev(f,i) for v in f]
    L={j:card(i,nd) for j,i in hon.items()}
    b={j:J(p,K(1)) for j,p in L.items()}
    F=monic(nd[:-1]);Fa=monic(j for j in nd if j!=a and j!=1)
    G=lambda p:J(F,p)
    kt={j:(J(Fa,i)-G(i)*J(Fa,a)/G(a))/ev(Fa,a) for j,i in hon.items()}
    kd=b['D']*y*y*(2*y-3*x);ke=-b['E']*x**3
    H=dict(D=kd/ke,E=K(1))
    U=-sum(H[j]*kt[j]*ev(card(t,[u,t]),s[j]) for j in 'DE')
    H['C']=-sum(H[j]*kt[j]*ev(card(u,[u,t]),s[j]) for j in 'DE')/kt['C']
    assert U and H['C']
    H['H']=U/kt['H']
    def selector(js):
        return {j:-ev(card(s[j],[s[i] for i in js]),t) if j in js else K(0) for j in 'CDE'}
    z6=selector('CDE');z7=selector('DE')
    def mdl(Z):
        return {j:Z[j]/H[j] for j in 'CDE'}|dict(H=1/H['H'])
    m6,m7=mdl(z6),mdl(z7)
    def fc(i):return sum(m6[j]*(J(p,i)-G(i)*J(p,a)/G(a)) for j,p in L.items())
    def gc(i,o,f0):
        return sum(m7[j]*(J(p,i)-G(i)*(J(p,a)*(i-o)/(G(a)*(a-o))+J(p,o)*(i-a)/(G(o)*(o-a)))) for j,p in L.items())+G(i)*(i-a)/(G(o)*(o-a))*f0
    c6=fc(c);h6=fc(q);assert c6 and h6
    assert c6!=gc(c,q,h6),(perm,'R H C')
    VCR=H['C']*c6;VHR=H['H']*gc(q,c,c6)
    AHC=(H['H']*h6-VHR)/z6['C']
    B={j:b[j]/H[j] for j in hon}|dict(R=K(0))
    def gates(rho,mu_rho):
        rh=K(rho);mh=K(mu_rho)
        al=-x*y*(1+rh)/2;et=(x+y)/2+(2*y-x)*rh/4
        kappa=lambda j:ke*(mh if j=='H' else rh)/4+B[j]*s[j]*(s[j]**2/2-al-et*s[j])
        cv=lambda j:B[j]*s[j]**2*((al-s[j]**2/4)/2+et*s[j]/3)
        V={j:cv(j) for j in hon}
        V['C']+=kappa('H')*AHC
        V['H']+=kappa('H')*VHR+kappa('C')*VCR
        return [V[j]-sum(V[k]*ev(card(s[k],[x,y]),s[j]) for k in 'DE') for j in 'CH']
    a0=gates(0,0);a1=[i-j for i,j in zip(gates(1,0),a0)];a2=[i-j for i,j in zip(gates(0,1),a0)]
    det=a1[0]*a2[1]-a2[0]*a1[1]
    assert not any(a0) and det
    print('PASS',''.join(map(str,perm)),'two first advances, reversed-order discrepancy, zero intercepts and nonzero 2x2 determinant',flush=True)
if __name__=='__main__':
    for perm in orbits():run(perm)
