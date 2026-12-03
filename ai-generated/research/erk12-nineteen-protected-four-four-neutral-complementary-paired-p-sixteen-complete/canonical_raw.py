"""Penultimate P at 16, canonical later-Q raw at 17."""
from itertools import combinations
from math import prod
from lobatto import K,roots,ev,J,monic,orbits

L=K

def setup(perm):
    a,q,c,d,e=[roots[j] for j in perm]
    nodes=[K(0),*roots,K(1)]
    def card(i):
        f=monic(j for j in nodes if j!=i);m=1/ev(f,i)
        return [m*u for u in f]
    xx=(c,q,d,e)
    l=[card(i) for i in xx]
    bc,bq,bd,be=[J(f,K(1)) for f in l]
    F=monic(nodes[:-1]);Fa=monic(i for i in nodes if i!=a and i!=1)
    def G(i):return J(F,i)
    fpa=ev(Fa,a)
    jfa=J(Fa,a)/G(a)
    kc,kq,kd,ke=[(J(Fa,i)-G(i)*jfa)/fpa for i in xx]
    F6={i:[J(p,i)-G(i)*J(p,a)/G(a) for p in l] for i in (c,q)}
    F7=[J(p,q)-G(q)*(J(p,a)*(q-c)/(G(a)*(a-c))+J(p,c)*(q-a)/(G(c)*(c-a))) for p in l]
    adj=G(q)*(q-a)/(G(c)*(c-a))
    x,y,v,t=1-e,1-d,1-c,1-q
    tau=-x/(2*(t-x))
    chi=1+2*tau*(y-x)/x
    hd=bd*y*y*(2*y-3*x)/(x*chi);he=-be*x*x
    bD=bd/hd;bE=be/he;Gq=bq*t*t/2;gD=(1+bD*y*y)/2
    Bd=-hd*kd/2;Be=be*x*x*ke/2
    assert Bd*(y-v)*(y-t)+Be*(x-v)*(x-t)
    E=lambda s:x/3-tau*(s-x)/3
    assert E(t)==x/2
    C=lambda z:2*(Bd*(y-t)*(y-z)+Be*(x-t)*(x-z))/(kc*(v-t))
    Q=lambda z:2*(Bd*(y-v)*(y-z)+Be*(x-v)*(x-z))/(t-v)
    guard=[(fn(L(0)),fn(L(1))-fn(L(0))) for fn in (C,Q)]
    guard+=[(-s,L(1)) for s in (x,y,v,t)]
    pp=lambda s:(s-y)*(s-x)
    A_RD=tau*(y-x)+x*gD;A_ER=-x/2;A_ED=-x*gD
    rR=-t*t/8
    L0=(t*A_RD/2-gD*y*y/4)/(y-x)
    def invtail(r0,r1):
        D=(r1-x*r0)/((y-x)*bD*y);ee=(r0-bD*y*D)/(bE*x)
        return D,ee

    def calc(z,order):
        Cz,Qz=C(z),Q(z);hc=Cz/(v-z); zh=kq*(t-z)/Qz
        T=Cz*Qz*(z-v)*pp(z)
        ss=dict(C=v,H=t,I=z,R=t,D=y,E=x)
        bb=dict(C=bc/hc,H=bq,I=L(0),R=L(0),D=bD,E=bE)
        hh=dict(C=L(1),H=L(0),I=L(1),R=L(1),D=L(1),E=L(1))
        ga={j:(hh[j]+bb[j]*ss[j]**2)/2 for j in ss}
        def sel(arr):
            return {j:L(1) if j=='R' else zh if j=='H' else
              -prod(((t-k)/(s-k) for i,k in arr if i!=j),start=L(1)) if any(i==j for i,_ in arr) else L(0)
              for j,s in ss.items()}
        Z6=sel([('I',z),('C',v),('D',y),('E',x)])
        Z7=sel([('I',z),('D',y),('E',x)])
        def trace(fs,Z):return sum((L(u)*v for u,v in zip(fs,[Z['C']/hc,zh,Z['D']/hd,Z['E']/he])),L(0))
        fC=hc*trace(F6[c],Z6)
        fH=trace(F6[q],Z6)
        gH=trace(F7,Z7)
        def build(edge):
            A={(i,j):L(0) for i in ss for j in ss}
            for h,(i,j) in enumerate(((1,0),(2,0),(2,1))):
                A[order[i],order[j]]=L(int(h==edge))
            for j in order:
                s=ss[j]; r0=ga[j];r1=bb[j]*s**3/3+hh[j]*E(s);r2=hh[j]*tau*(s-x)
                for i in order:
                    if A[i,j]:
                        r0-=bb[i]*ss[i]
                        r1-=bb[i]*ss[i]**2
                        r2-=hh[i]
                A['D',j],A['E',j]=invtail(r0,r1)
                A['R',j]=r2-A['D',j]-A['E',j]
            A['R','D']=A_RD;A['E','R']=A_ER;A['E','D']=A_ED
            def adv(i,Z):return sum((A[i,j]*Z[j] for j in ss),L(0))
            ret=dict(fC=adv('C',Z6)-fC,fH=adv('H',Z6)-fH,
                     gH=adv('H',Z7)-gH-L(adj)*adv('C',Z7)/hc)
            def rd(j):
                s=ss[j]
                return sum((ga[i]*ss[i]*A[i,j] for i in ss),L(0))-ga[j]*s*s/4
            rH=rd('H')
            rc=(rd('C')-L0*(v-x))/pp(v)
            ri=(rd('I')-L0*(z-x))/pp(z)
            rr=(rR+rH*zh-L0*(t-x))/pp(t)
            ret.update(rCI=rc-ri,rIR=ri-rr)
            return ret
        gs=build(-1); effects=[build(i) for i in range(3)]
        return {j:[(col[j]-g)*T for col in effects]+[g*T] for j,g in gs.items()}
    return calc,guard

def det(M):
    a,b,c,d=M
    # expand along first two rows
    ans=L(0)
    for i,j in [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]:
        k,l=(x for x in range(4) if x not in (i,j))
        vi=(a[i]*b[j]-a[j]*b[i])*(c[k]*d[l]-c[l]*d[k])
        ans+=vi if (i+j)%2 else -vi
    return ans
def interpolate(grid,ys):
    res=[L(0)];f=[L(1)]
    for z,u in zip(grid,ys):
        c=(u-ev(res,z))/ev(f,z)
        if len(res)<len(f):res.extend([L(0)]*(len(f)-len(res)))
        if c:res=[r+c*v for r,v in zip(res,f)]
        f=[a-z*b for a,b in zip([0]+f,f+[0])]
    while res and not res[-1]:res.pop()
    return res
def divroot(pol,z):
    if not pol:return None
    ys=[pol[-1]]
    for x in pol[-2::-1]:ys.append(x+z*ys[-1])
    if ys[-1]:return None
    return ys[-2::-1]
def run(perm,orders):
    calc,guard=setup(perm)
    grid=[z for z in range(2,70) if all(b*z+a for a,b in guard)][:27]
    assert len(grid)==27
    for o in orders:
        groups=list(combinations(('fC','fH','gH','rCI','rIR'),4))
        pts=25
        ds=[[] for _ in groups]
        for z in grid[:pts+2]:
            M=calc(L(z),o)
            for li,rows in zip(ds,groups):li.append(det([M[i] for i in rows]))
        # After clearing poles every row entry has degree at most six.
        # Use 25 exact points for a determinant and keep two further checks.
        ps=[interpolate(grid[:pts],g[:pts]) for g in ds]
        assert all(ev(poly,z)==g for poly,ls in zip(ps,ds)
                   for z,g in zip(grid[pts:pts+2],ls[pts:]))
        # Remove factors proven not to vanish at the true exterior.
        for j,poly in enumerate(ps):
            if not poly:continue
            for a,b in guard:
                if not b:assert a;continue
                rz=-a/b
                while (q:=divroot(poly,rz)) is not None:poly=q
            ps[j]=poly
        ps=[a for a in ps if a]
        assert len(ps)>=2,(perm,o)
        for ai in range(len(ps)):
            for bi in range(ai):
                a,b=ps[ai],ps[bi]
                while b:
                    a=list(a)
                    d=1/b[-1]
                    while len(a)>=len(b):
                        k=len(a)-len(b);c=a[-1]*d
                        for i,bb in enumerate(b):a[i+k]-=c*bb
                        while a and not a[-1]:a.pop()
                    a,b=b,a
                if len(a)==1:
                    a[0].inv()
                    print('PASS', ''.join(map(str,perm)),o, 'degrees',len(ps[ai])-1,len(ps[bi])-1,'pairs',ai,bi,flush=True)
                    break
            else:continue
            break
        else:raise AssertionError((perm,o,"no coprime pair"))

if __name__=="__main__":
    for perm in orbits():run(perm,["ICH","IHC","CIH","CHI","HIC","HCI"])
