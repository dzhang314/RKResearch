"""Exact guarded quotient certificates for noncanonical exterior-sixteen."""
import sys
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
"erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete"))
from lobatto import K,roots,monic,J,ev,orbits
from polynomial import P0,R,degdrop

class BadGuard(Exception):
    def __init__(self,g,name):self.g=g;self.name=name

def invpoly(a,m):
    u,v=m,a; x,y=P0(0),P0(1)
    while v:
        q,r=u.div(v);u,v=v,r;x,y=y,x-q*y
    if u.degree()!=0:return None,u
    return x/u.c[0],None
class X:
    # Polynomial algebra over one guarded U-root. Quotient need not be a field.
    mod=P0(1)
    __slots__=('a',)
    def __init__(self,p=0):
        p=p.a if isinstance(p,X) else P0(p)
        self.a=p.div(X.mod)[1] if len(p)>=len(X.mod) else p
    def __add__(a,b):return X(a.a+X(b).a)
    __radd__=__add__
    def __neg__(a):return X(-a.a)
    def __sub__(a,b):return a+-X(b)
    def __rsub__(a,b):return X(b)+-a
    def __mul__(a,b):return X(a.a*X(b).a)
    __rmul__=__mul__
    def inverse(a,name='constant'):
        if len(a.a)==1:return X(1/a.a.c[0])
        rr,g=invpoly(a.a,X.mod)
        if rr is None:raise BadGuard(g,name)
        return X(rr)
    def __truediv__(a,b):return a*X(b).inverse()
    def __rtruediv__(a,b):return X(b)*a.inverse()
    def __pow__(a,n):
        s=X(1)
        for _ in range(n):s=s*a
        return s
    def __bool__(a):return bool(a.a)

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
    U=P0([0,1]);h={}
    for j,g,kj in [('C','B',Kc),('B','C',Kf)]:
        den=kj*(s[j]-s[g])
        h[j]=P0([-Kd*(D-s[g])/den,-(t-s[g])/den])
        assert h[j].degree()==1
    R.pp.cache_clear()
    R.factors=dict(U=U,C=h['C'],B=h['B'])
    def comp(tags):
        return {j:-ev(card(s[j],[s[i] for i in tags]),t) for j in tags}
    Z0=comp('CBD');Z1=comp('BD')
    assert all(Z0.values()) and all(Z1.values())
    def trace(rows,Z):
        return (sum((R.of(rows[j]*Z[j],j) for j in Z if j!='D'),R(0))
                +rows['D']*Z['D']+R.of(rows['H']*Kq,'U'))
    fc=trace(ff['C'],Z0);fb=trace(ff['B'],Z0);gb=trace(gg,Z1)
    B={j:(R.of(b[j],j) if j in 'CB' else R(b[j]) if j=='D' else R(0)) for j in s}
    guards=list(R.factors.values())
    pc=degdrop(fc.n,guards);pg=degdrop(gb.n,guards)
    assert pc.gcd(pg)==1,(perm,penult,'CBR',pc.degree(),pg.degree())

    Dlt=[K(1),-2+2*y/x,2*y/x]
    Nt=[K(0),-y,2*y]
    et=[(y*y*(Dlt[j]-int(j<=1))-x*Nt[j])/(2*(y-x)) for j in range(3)]
    al=[x*Nt[j]/2-x*et[j] for j in range(3)]
    cs=[-b['D']*y**3/2,-b['D']*y**3/2,K(0)] if penult=='D' else [-b['D']*x**3/2,-b['D']*x*x*(3*y-2*x)/2,K(0)]
    bHmu=R.of(b['H']*Kq,'U')
    def gates(edges,j0,ix): # all R-column taps supplied already multiplied by lambda
        Dt,At,Et,Ct=Dlt[ix],al[ix],et[ix],cs[ix]
        def w(j):
            r=s[j]
            f=(bHmu if j=='H' else B[j])*r*r*((At-Dt*r*r/4)/2+Et*r/3)
            for (i,k),tap in edges.items():
                if k!=j:continue
                v=s[i]
                f+=(Ct+B[i]*v*(Dt*v*v/2-At-Et*v))*tap
            return f
        Dval=w('D');tval=w('R')+w('H')
        u=s[j0]
        return w(j0)-(Dval*(u-t)/(D-t)+tval*(u-D)/(t-D))

    XiB=R(h['B'])*gb
    XY=R(h['C'])*fc
    XiB2=R(h['B'])*(gb+R(cal)*XY*R.of(1,'C'))
    ABC=(R(h['B'])*fb-XiB2)/Z0['C']
    for order,edges in [('CRB',{('B','R'):XiB}),('RCB',{('C','R'):XY,('B','R'):XiB2,('B','C'):ABC})]:
        labels='B' if order=='CRB' else 'BC'
        assert all(not gates(edges,j,2) for j in labels),(perm,penult,order,'quadratic term')
        A0=gates(edges,labels[0],0);A1=gates(edges,labels[0],1)
        if order=='CRB':
            cand=pc
        else:
            B0=gates(edges,labels[1],0);B1=gates(edges,labels[1],1)
            cand=degdrop((A0*B1-A1*B0).n,guards)
        assert cand and cand.degree()>0,(perm,penult,order)
        # Before solving for tau, separate a potential factor on which the first
        # coefficient vanishes. In the actual replay no such factor survives.
        assert cand.gcd(A1.n)==1,(perm,penult,order,'zero linear coefficient')
        def check(mod):
            X.mod=mod
            Uj=X(U)
            def evalr(r):
                den=Uj**r.d['U'] * X(h['C'])**r.d['C'] * X(h['B'])**r.d['B']
                return X(r.n)*den.inverse('loading')
            tau=-evalr(A0)*evalr(A1).inverse('linear coefficient')
            chi=1+2*tau*(y-x)/x
            delta1=sum(X(Dlt[i])*tau**i for i in range(3))
            z=sum(X(Nt[i])*tau**i for i in range(3))*delta1.inverse('slope Delta')
            E=lambda s:s/3+tau*(2*y/(3*x)-1)*(s-x)
            hn={last:X(-b[last]*x*x),penult:X(-b[penult]*y*y)*chi.inverse('chi')}
            L=(t-z)*(hn['D']*(D-z)).inverse('D clock')
            mu=L*hn['H']*Kq*Uj.inverse('U')
            lam=1-mu
            tn={j:X(v) for j,v in s.items()}|{'I':z}
            delj={j:(tn[j]-z)*(t-z).inverse('Q clock') for j in s}
            for j in 'CB':
                hn[j]=X(h[j])*(L*delj[j]).inverse('earlier P clock')
            bb={j:X(b[j])*hn[j].inverse('h honest') if j in 'CBDH' else X(0) for j in tn}
            gg={j:(bb[j]*u*u+1)/2 for j,u in tn.items()}
            aa={(i,j):X(0) for i in tn for j in tn}
            def put(i,j,val):
                aa[i,j]=val*delj[j]*delj[i].inverse('edge clock')
            abr=evalr(XiB if order=='CRB' else XiB2)*lam.inverse('lambda')
            put('B','R',abr)
            if order=='CRB':
                abc=(X(h['B'])*evalr(fb)-evalr(XiB))/Z0['C']
            else:
                put('C','R',evalr(XY)*lam.inverse('lambda'))
                abc=evalr(ABC)
            put('B','C',abc)
            aa[last,penult]=-x*gg[penult]
            def suffix(j):
                u=tn[j]
                z0=gg[j]-sum(bb[i]*tn[i]*aa[i,j] for i in 'RCB')
                z1=bb[j]*u**3/3+E(u)-sum(bb[i]*tn[i]**2*aa[i,j] for i in 'RCB')
                z2=tau*(u-x)-sum(aa[i,j] for i in 'RCB')
                aa[penult,j]=(z1-x*z0)*((y-x)*bb[penult]*y).inverse('ordinary penult')
                aa[last,j]=(z0-bb[penult]*y*aa[penult,j])*(bb[last]*x).inverse('ordinary last')
                aa['I',j]=z2-aa[penult,j]-aa[last,j]
            for j in 'RCBI':suffix(j)
            assert not aa['I','I'],(perm,penult,order,'literal diagonal')
            def r(j,k):
                return sum(gg[i]*tn[i]**(k-1)*aa[i,j] for i in tn)-gg[j]*tn[j]**k/(k+2)
            def approx(j,k):
                nd={'I':z,'D':X(D),'H':X(t)}
                vals={'I':r('I',k),'D':r('D',k),'H':lam*r('R',k)+mu*r('H',k)}
                def term(i):
                    out=vals[i]
                    for v in nd:
                        if v!=i:out=out*(tn[j]-nd[v])*(nd[i]-nd[v]).inverse('residual clock')
                    return out
                return sum(term(i) for i in nd)
            if order=='CRB':
                aa['R','C']=2*(approx('C',2)-r('C',2))*(t-z).inverse('r2 raw coefficient')
                suffix('C')
            assert all(not r(j,2)-approx(j,2) for j in 'CB'),(perm,penult,order,'paid r2 check')
            sig={j:(r(j,3)-approx(j,3))*((tn[j]-z)*(tn[j]-D)*(tn[j]-t)).inverse('cubic residual clock') for j in 'CB'}
            res=(sig['C']-sig['B']).a
            assert mod.gcd(res)==1,(perm,penult,order,'r3',mod.degree(),mod.gcd(res).degree())
        mod=cand
        strips=[]
        while mod.degree()>0:
            try:check(mod);break
            except BadGuard as ex:
                g=mod.gcd(ex.g)
                assert g.degree()>0
                strips.append((ex.name,g.degree()))
                mod=degdrop(mod,[g])
        assert not strips,(perm,penult,order,strips)
        print('PASS',''.join(map(str,perm)),penult,order,cand.degree(),mod.degree(),strips,flush=True)
    R.pp.cache_clear()

if __name__=='__main__':
    import sys
    i=int(sys.argv[1]) if len(sys.argv)>1 else 0
    j=int(sys.argv[2]) if len(sys.argv)>2 else len(orbits())
    for perm in orbits()[i:j]:
        for pen in 'HD':run(perm,pen)
