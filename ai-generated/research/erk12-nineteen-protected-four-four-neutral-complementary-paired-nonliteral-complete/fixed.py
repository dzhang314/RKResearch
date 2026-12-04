"""Exterior-before-first-score and singular-slope linear rank certificates."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
    "erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete"))
from lobatto import K,roots,monic,ev,J,orbits
def rk(a):
    a=[r.copy() for r in a];n=len(a);j=0
    for k in range(len(a[0])):
        p=next((i for i in range(j,n) if a[i][k]),None)
        if p is None:continue
        a[j],a[p]=a[p],a[j];u=1/a[j][k]
        for i in range(j+1,n):
            if a[i][k]:
                a[i]=[x-a[i][k]*u*y for x,y in zip(a[i],a[j])]
        j+=1
        if j==n:return j
    return j

def run(pi,which):
    a,q,c,d,e=[roots[k] for k in pi];hon=dict(H=q,C=c,D=d,E=e)
    s={j:1-i for j,i in hon.items()}|dict(R=1-q)
    t,u,y,x=[s[j] for j in 'HCDE'];nd=[K(0),*roots,K(1)]
    def card(i,nd):
        f=monic(k for k in nd if k!=i);return [v/ev(f,i) for v in f]
    L={j:card(i,nd) for j,i in hon.items()};b={j:J(p,K(1)) for j,p in L.items()}
    F=monic(nd[:-1]);Fa=monic(i for i in nd if i!=a and i!=1);G=lambda i:J(F,i)
    kt={j:(J(Fa,i)-G(i)*J(Fa,a)/G(a))/ev(Fa,a) for j,i in hon.items()}
    h=dict(E=-b['E']*x*x)
    if which=='before':
        chi=b['D']*y*y*kt['D']*(y-u)*(y-t)/(h['E']*kt['E']*(x-u)*(x-t))
        tau=(chi-1)*x/(2*(y-x));assert tau and tau!=K(1)/2
        h['D']=-b['D']*y*y/chi
        av=(1-2*tau)*t+3*tau*y;gv=(1-2*tau+2*tau*(tau+1)*y/x)*t-tau*(2*tau-1)*y
        h['H']=-b['H']*t*t*av/gv
        m=-sum(h[j]*kt[j]*(s[j]-u) for j in 'DE')/(t-u)
        h['C']=-sum(h[j]*kt[j]*(s[j]-t) for j in 'DE')/(kt['C']*(u-t))
        orders=['CR','RC']
    else:
        s['I']=z=K(0);tau=K(1)/2
        h.update(H=-x*b['H']*t,D=-x*b['D']*y)
        m=-sum(h[j]*kt[j]*(s[j]-u)*s[j] for j in 'DE')/((t-u)*t)
        h['C']=-sum(h[j]*kt[j]*(s[j]-t)*s[j] for j in 'DE')/((u-t)*u*kt['C'])
        orders=['CRI','RCI','RIC']
    assert all(h.values()) and m
    mu=h['H']*kt['H']/m;lam=1-mu;assert mu and lam
    bb={j:b[j]/h[j] if j in b else K(0) for j in s}
    ga={j:(bb[j]*s[j]**2+1)/2 for j in s}
    Ee=lambda v:v/3+tau*(2*y/(3*x)-1)*(v-x)
    def selector(nodes):
        ns=[s[j] for j in nodes]
        return {j:mu if j=='H' else lam if j=='R' else -ev(card(s[j],ns),t) if j in nodes else K(0) for j in s}
    Z1=selector('CDE')
    f7={j:h[j]*sum(Z1[k]/h[k]*(J(p,i)-G(i)*(J(p,a)*(i-c)/(G(a)*(a-c))+J(p,c)*(i-a)/(G(c)*(c-a)))) for k,p in L.items()) for j,i in hon.items() if j!='C'}
    cal={j:h[j]*G(i)*(i-a)/(h['C']*G(c)*(c-a)) for j,i in hon.items() if j!='C'}
    if which!='before':
        Z=selector('ICDE')
        f6={j:h[j]*sum(Z[k]/h[k]*(J(p,i)-G(i)*J(p,a)/G(a)) for k,p in L.items()) for j,i in hon.items()}
    for o in orders:
        full=o+'HDE';edges=[(v,w) for i,v in enumerate(full) for w in full[:i]]
        def forms(k):
            A={uv:K(int(j==k)) for j,uv in enumerate(edges)}
            tap=lambda i,j:A.get((i,j),K(0))
            adv=lambda i,Z:sum(tap(i,j)*v for j,v in Z.items())
            rows=[]
            for j in full:
                rows+= [sum(tap(i,j)*bb[i]*s[i] for i in s)-ga[j],sum(tap(i,j)*bb[i]*s[i]**2 for i in s)-bb[j]*s[j]**3/3-Ee(s[j]),sum(tap(i,j) for i in s)-tau*(s[j]-x)]
            if which!='before':rows.extend([adv(j,Z)-f6[j] for j in 'CH'])
            rows.extend([adv('H',Z1)-cal['H']*adv('C',Z1)-f7['H']])
            def rr(j):return sum(ga[i]*s[i]*tap(i,j) for i in s)-ga[j]*s[j]**2/4
            if which=='before':
                rows.append(mu*rr('H')+lam*rr('R')-sum(rr(i)*ev(card(s[i],[u,y,x]),t) for i in 'CDE'))
            else:
                for j in 'CH':
                    v=rr(j) if j=='C' else mu*rr('H')+lam*rr('R')
                    rows.append(v-sum(rr(i)*ev(card(s[i],[z,y,x]),s[j]) for i in 'IDE'))
            return rows
        w0=forms(-1);mat=list(map(list,zip(*[[i-j for i,j in zip(forms(k),w0)] for k in range(len(edges))])))
        r0=rk(mat);r1=rk([r+[v] for r,v in zip(mat,w0)])
        print('PASS',''.join(map(str,pi)),which,o,r0,r1,flush=True);assert r1>r0
if __name__=='__main__':
    import sys
    for p in orbits()[:int(sys.argv[1]) if len(sys.argv)>1 else 15]:
        for which in ('before','half'):run(p,which)
