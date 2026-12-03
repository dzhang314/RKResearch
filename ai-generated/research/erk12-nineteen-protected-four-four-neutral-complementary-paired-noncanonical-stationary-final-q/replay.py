"""Exact stationary noncanonical later-Q final-pair exclusion.

Uses the fixed Lobatto field representation and polynomial arithmetic
pinned in PUBLIC_DEPENDENCIES.tsv (python-flint 0.9.0).
"""
from itertools import combinations,permutations
import sys
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
"erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete"))
from lobatto import K,roots,monic,J,ev,orbits
from polynomial import P0,det4,degdrop

orders=[''.join(x) for x in permutations('CRIY') if x.index('R')<x.index('I') and x.index('C')<x.index('Y')]
# C,Y = chronological first two P-scores, D final or penultimate P-score,
# H final/penultimate Q score, and R,I as usual.
def setup(perm):
    a,q,c,f,d=[roots[j] for j in perm]
    nodes=[K(0),*roots,K(1)]
    def cardinal(i,levels):
        b=monic(j for j in levels if j!=i)
        return [u/ev(b,i) for u in b]
    Qdict=dict(C=c,Y=f,D=d,H=q)
    L={j:cardinal(i,nodes) for j,i in Qdict.items()}
    beta={j:J(p,K(1)) for j,p in L.items()}
    F=monic(nodes[:-1]);Fa=monic(i for i in nodes if i!=a and i!=1)
    def G(i):return J(F,i)
    fpa=ev(Fa,a);jfa=J(Fa,a)/G(a)
    KK={j:(J(Fa,i)-G(i)*jfa)/fpa for j,i in Qdict.items()}
    assert all(KK.values()) and all(beta.values())
    yp={j:1-i for j,i in Qdict.items()}
    d0,t=yp['D'],yp['H']
    s={**yp,'R':t,'I':K(0)}
    hH=-beta['H']*t*t;hD=-beta['D']*d0*d0
    V=hH*KK['H']
    Ud=hD*KK['D']
    fixed_h={'D':hD,'H':hH}
    p1,p2=yp['C'],yp['Y']
    card={j:cardinal(yp[j],[K(0),p1,p2]) for j in 'CY'}
    hpol={j:P0([-Ud*ev(card[j],d0)/KK[j],-ev(card[j],t)/KK[j]]) for j in 'CY'}
    assert all(hpol[j].degree()==1 for j in 'CY')
    a0={j:[J(L[i],x)-G(x)*J(L[i],a)/G(a) for i in Qdict] for j,x in Qdict.items()}
    a1={j:[J(L[i],x)-G(x)*(J(L[i],a)*(x-c)/(G(a)*(a-c))+J(L[i],c)*(x-a)/(G(c)*(c-a))) for i in Qdict] for j,x in Qdict.items() if j!='C'}
    a2={j:G(x)*(x-a)/(G(c)*(c-a)) for j,x in Qdict.items() if j!='C'}
    def trial(M,o):
        hh={j:hpol[j](M) for j in 'CY'}|fixed_h
        assert M and M!=V and all(hh.values())
        l1=1-V/M
        b={j:beta[j]/hh[j] for j in Qdict}|dict(I=K(0),R=K(0))
        g={j:(b[j]*s[j]**2+1)/2 for j in s}
        assert all(not g[j] for j in o[o.index('I')+1:])
        def sel(sub):
            return {j:l1 if j=='R' else 1-l1 if j=='H' else -ev(cardinal(s[j],[s[i] for i in sub]),t) if j in sub else K(0) for j in s}
        Z6=sel('ICYD')
        Z7s={0:sel('ICY'),2:sel('IYD')}
        def trace(fs,Z):return sum(fs[i]*Z[j]/hh[j] for i,j in enumerate(Qdict))
        f6={j:hh[j]*trace(v,Z6) for j,v in a0.items()}
        f7s={k:{j:hh[j]*trace(v,Z) for j,v in a1.items()} for k,Z in Z7s.items()}
        edges=[(i,j) for k,j in enumerate(o) for i in o[k+1:] if i!='I']
        # The I predecessor-column reads, if any, are the single newly solved γ slots.
        def build(E):
            A={(i,j):K(0) for i in s for j in s}
            for h,(i,j) in enumerate(edges):A[i,j]=K(int(h==E))
            for k,j in enumerate(o):
                if k<o.index('I'):
                    A['I',j]=(g[j]*s[j]/3-sum(g[i]*A[i,j] for i in o[k+1:] if i!='I'))*2
                p0=g[j]-sum(b[i]*s[i]*A[i,j] for i in o[k+1:])
                p1=2*g[j]*s[j]/3-sum(b[i]*s[i]**2*A[i,j] for i in o[k+1:])
                A['D',j]=(p1-t*p0)/((d0-t)*b['D']*d0)
                A['H',j]=(p0-b['D']*d0*A['D',j])/(b['H']*t)
            def adv(Z,j):return sum(A[j,i]*Z[i] for i in s)
            def rr(m,j):return sum(g[i]*s[i]**(m-1)*A[i,j] for i in s)-g[j]*s[j]**m/(m+2)
            ret={j:adv(Z6,j)-f6[j] for j in Qdict}
            for k,Z7 in Z7s.items():
                f7=f7s[k]
                for j in a1:
                    ret['g'+str(k)+j]=adv(Z7,j)-f7[j]-hh[j]*a2[j]*adv(Z7,'C')/hh['C']
            fs={j:s[j]*(s[j]-d0) for j in s}
            z0=rr(2,'R')*l1/fs['R']
            ret.update(rC=rr(2,'C')-z0*fs['C'],rY=rr(2,'Y')-z0*fs['Y'])
            return ret
        c=build(-1); rs=[build(j) for j in range(len(edges))]
        return {j:[D[j]-v for D in rs]+[v] for j,v in c.items()}
    guards=[P0([0,1]),P0([-V,1]), *hpol.values()]
    def cleared(M):
        return M*(M-V)*hpol['C'](M)*hpol['Y'](M)
    return (trial,guards,cleared,hpol,beta,s)

def rank(A):
    M=[a[:] for a in A]
    nc=len(M[0]); r=0
    for j in range(nc):
        k=next((k for k in range(r,len(M)) if M[k][j]),None)
        if k is None:continue
        M[k],M[r]=M[r],M[k]
        d=1/M[r][j]
        M[r]=[v*d for v in M[r]]
        for p in range(r+1,len(M)):
            if M[p][j]:M[p]=[v-M[p][j]*b for v,b in zip(M[p],M[r])]
        r+=1
    return r

def interp(xs,ys):
    s=P0(0);f=P0(1)
    for x,y in zip(xs,ys):
        s+=f*((y-s(x))/f(x));f*=P0([-x,1])
    return s

def generic(trial,guards,cleared,o):
    grid=[K(x) for x in range(2,65) if cleared(K(x))][:23]
    vals=[trial(x,o) for x in grid]
    # Select only enough affine equations to force no solution; full degree bound
    # for each row is <=5 after multiplying by the four guarded linear factors.
    s0=[cleared(x)**4 for x in grid]
    if o[0]=='C':
        p=interp(grid[:9],[cleared(x)*r['C'][-1] for x,r in zip(grid,vals)][:9])
        assert all(not a for r in vals for a in r['C'][:-1])
        assert all(p(x)==cleared(x)*r['C'][-1] for x,r in zip(grid,vals))
        if o=='CYRI':
            g=interp(grid[:9],[cleared(x)*r['g2Y'][-1] for x,r in zip(grid,vals)][:9])
            assert all(not a for r in vals for a in r['g2Y'][:-1])
            assert all(g(x)==cleared(x)*r['g2Y'][-1] for x,r in zip(grid,vals))
        else:
            # Only A_{Y,R} occurs in both g2Y and rY. Their coefficient-
            # constant two-by-two minor is a scalar necessary condition.
            assert o=='CRYI'
            for r in vals:
                su=[i for i,z in enumerate(r['g2Y'][:-1]) if z]
                assert len(su)==1
                assert all(not z for i,z in enumerate(r['rY'][:-1]) if i!=su[0])
            j=next(i for i,z in enumerate(vals[0]['g2Y'][:-1]) if z)
            ds=[cleared(x)**2*(r['g2Y'][j]*r['rY'][-1]-r['g2Y'][-1]*r['rY'][j]) for x,r in zip(grid,vals)]
            g=interp(grid[:13],ds[:13])
            assert all(g(x)==u for x,u in zip(grid,ds))
        p,g=(degdrop(f,guards) for f in (p,g))
        assert p.gcd(g)==1,(o,p.degree(),g.degree())
        return p.degree(),g.degree()
    F=[]
    for ss in [("C","Y","g0Y","rC"),("C","Y","g0Y","rY")]:
        ls=[det4([[P0(u) for u in v[j]] for j in ss]).c for v in vals]
        ls=[(a[0] if a else K(0))*s for a,s in zip(ls,s0)]
        if not any(ls):continue
        p=interp(grid[:21],ls[:21])
        assert all(p(x)==y for x,y in zip(grid[21:],ls[21:])),(ss,p.degree())
        pp=degdrop(p,guards)
        if not pp:continue
        assert pp.degree()>=0
        for rr,g in F:
            if pp.gcd(g)==1:
                return pp.degree(),g.degree()
        F.append((ss,pp))
    raise AssertionError((o,[(k,g.degree()) for k,g in F]))

def run(perm):
    trial,guards,cleared,hp,beta,s=setup(perm)
    tag=''.join(map(str,perm))
    for o in orders:
        later=[j for j in o[o.index('I')+1:] if j in 'CY']
        if later:
            m=-(hp[later[0]].c[0]+beta[later[0]]*s[later[0]]**2)/hp[later[0]].c[1]
            assert cleared(m)
            if len(later)==2:
                assert hp[later[1]](m)+beta[later[1]]*s[later[1]]**2,(perm,o)
                print('PASS',tag,o,'two later reads inconsistent',flush=True)
                continue
            mat=trial(m,o)
            A=list(mat.values())
            x,y=rank([row[:-1] for row in A]),rank(A)
            assert (x,y)==(3,4),(perm,o,x,y)
            print('PASS',tag,o,'ranks',x,y,flush=True)
        else:
            ds=generic(trial,guards,cleared,o)
            print('PASS',tag,o,'degrees',*ds,'gcd 1',flush=True)

if __name__=='__main__':
    for perm in orbits():run(perm)
