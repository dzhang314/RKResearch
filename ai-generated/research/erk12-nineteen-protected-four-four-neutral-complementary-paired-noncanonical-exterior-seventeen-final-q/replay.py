"""Exact one-loading reduction for the noncanonical exterior-17 tail."""
import sys
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
"erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete"))
from lobatto import K,roots,monic,J,ev,orbits
from polynomial import P0,R,degdrop

def run(perm,penult):
    a,q,c,f,d=[roots[j] for j in perm]
    nd=[K(0),*roots,K(1)]
    hh=dict(C=c,B=f,D=d,H=q)
    s={j:1-i for j,i in hh.items()}
    def card(x,nodes):
        p=monic(j for j in nodes if j!=x);q=ev(p,x)
        return [j/q for j in p]
    LL={j:card(i,nd) for j,i in hh.items()}
    b={j:J(p,K(1)) for j,p in LL.items()}
    F=monic(nd[:-1]);Fa=monic(j for j in nd if j!=a and j!=1)
    def G(x):return J(F,x)
    Kq,Kc,Kf,Kd=[(J(Fa,i)-G(i)*J(Fa,a)/G(a))/ev(Fa,a) for i in (q,c,f,d)]
    assert Kq and Kc and Kf and Kd and all(b.values())
    ff={j:{u:J(p,i)-G(i)*J(p,a)/G(a) for u,p in LL.items()} for j,i in hh.items() if j in 'CB'}
    gg={u:J(p,f)-G(f)*(J(p,a)*(f-c)/(G(a)*(a-c))+J(p,c)*(f-a)/(G(c)*(c-a))) for u,p in LL.items()}
    cal=G(f)*(f-a)/(G(c)*(c-a))
    last='H' if penult=='D' else 'D';x,y=s[last],s[penult]
    t=s['H'];D=s['D'];s['R']=t
    kap={last:-b[last]*x**3,penult:b[penult]*y*y*(2*y-3*x)}
    assert all(kap.values())
    fact=kap['H']/kap['D']
    c1=kap['D']/4
    U=P0([0,1]); V=Kq*fact
    h={}
    for j,g,kj in [('C','B',Kc),('B','C',Kf)]:
        den=kj*(s[j]-s[g])
        h[j]=P0([-Kd*(D-s[g])/den,-(t-s[g])/den])
        assert h[j].degree()==1
    R.pp.cache_clear()
    R.factors=dict(U=U,W=U-V,C=h['C'],B=h['B'])
    lam=R.of(U-V,'U');mu=R.of(V,'U');lami=R.of(U,'W')
    def comp(tags):
        return {j:-ev(card(s[j],[s[i] for i in tags]),t) for j in tags}
    Z0=comp('CBD');Z1=comp('BD')
    assert all(Z0.values()) and all(Z1.values())
    def trace(rows,Z):
        return (sum((R.of(rows[j]*Z[j],j) for j in Z if j!='D'),R(0))
                +rows['D']*Z['D']+R.of(rows['H']*Kq,'U'))
    fc=trace(ff['C'],Z0);fb=trace(ff['B'],Z0);gb=trace(gg,Z1)
    B={j:(R.of(b[j],j) if j in 'CB' else R(b[j]/fact) if j=='H' else R(b[j]) if j=='D' else R(0)) for j in s}
    guards=list(R.factors.values())

    # C,B,R: C's grade-six advance is zero; the grade-seven input
    # omitting C gives no advance at B.
    pc=degdrop(fc.n,guards);pg=degdrop(gb.n,guards)
    assert pc.gcd(pg)==1,(perm,penult,'CBR',pc.degree(),pg.degree())
    print('PASS',''.join(map(str,perm)),penult,'CBR',pc.degree(),pg.degree(),flush=True)

    def gates(edges,recip):
        al=-x*y*(1+recip)/2
        be=(x+y)/2+(2*y-x)*recip/4
        def w(j):
            r=s[j]
            f=B[j]*r*r*((al-r*r/4)/2+be*r/3)
            for (i,k),tap in edges.items():
                if k!=j:continue
                u=s[i]
                f+=(c1*recip+B[i]*u*(u*u/2-al-be*u))*tap
            return f
        Dval=w('D');tval=lam*w('R')+mu*w('H')
        def delta(j):
            u=s[j]
            return w(j)-(Dval*(u-t)/(D-t)+tval*(u-D)/(t-D))
        return [delta(j) for j in 'CB']

    # C,R,B: its grade-seven comparison at B with C omitted fixes B <- R.
    edges={('B','R'):R(h['B'])*gb*lami}
    g0=gates(edges,0)[1];g1=gates(edges,1)[1]
    assert not g0,(perm,penult,'CRB still depends on tau')
    p=degdrop(g1.n,guards)
    assert pc.gcd(p)==1,(perm,penult,'CRB',pc.degree(),p.degree())
    print('PASS',''.join(map(str,perm)),penult,'CRB',pc.degree(),p.degree(),flush=True)

    # R,C,B: two grade-six comparisons and grade seven omitting C from input.
    acr=R(h['C'])*fc*lami
    abr=R(h['B'])*(gb+R(cal)*acr*lam*R.of(1,'C'))*lami
    abc=(R(h['B'])*fb-lam*abr)/Z0['C']
    edges={('C','R'):acr,('B','R'):abr,('B','C'):abc}
    g0=gates(edges,0);g1=gates(edges,1)
    assert not any(g0),(perm,penult,'RCB still depends on tau')
    pp,qq=[degdrop(r.n,guards) for r in g1]
    assert pp.gcd(qq)==1,(perm,penult,'RCB',pp.degree(),qq.degree())
    print('PASS',''.join(map(str,perm)),penult,'RCB',pp.degree(),qq.degree(),flush=True)
    R.pp.cache_clear()

if __name__=='__main__':
    for perm in orbits():
        for pen in 'HD':run(perm,pen)
