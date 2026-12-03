"""Third honest P at 16, penultimate honest P at 17."""
from itertools import combinations
from math import prod
from functools import lru_cache
from collections import Counter
from flint import nmod_poly
from lobatto import K,roots,ev,J,monic,orbits
from polynomial import P0,R,ONE,ZERO,T,degdrop,det2,det3,det4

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
    fpa=ev(Fa,a);jfa=J(Fa,a)/G(a)
    kc,kq,kd,ke=[(J(Fa,i)-G(i)*jfa)/fpa for i in xx]
    F6={label:[J(p,i)-G(i)*J(p,a)/G(a) for p in l] for label,i in zip('CHDE',xx)}
    F7={label:[J(p,i)-G(i)*(J(p,a)*(i-c)/(G(a)*(a-c))+J(p,c)*(i-a)/(G(c)*(c-a))) for p in l] for label,i in zip('HDE',xx[1:])}
    adj={label:G(i)*(i-a)/(G(c)*(c-a)) for label,i in zip('HDE',xx[1:])}
    x,y,v,t=1-e,1-d,1-c,1-q
    chi=1+T*((2*y-2*x)/x)
    Aa=P0(v)+T*(3*y-2*v)
    Gv=(1-2*T+T*(T+1)*(2*y/x))*v-T*(2*T-1)*y
    assert Aa.gcd(Gv)==1
    Hc=Aa*(-bc*v**2)
    Bd=bd*y*y*kd/2;Be=be*x*x*ke/2
    u=2*Bd*(y-t)/(kc*(v-t));vv=2*Be*(x-t)/(kc*(v-t))
    D=Hc*chi-Gv*(u+chi*vv)
    N=Hc*chi*v-Gv*(u*y+chi*vv*x)
    miss=chi*(vv*(x-v))+u*(y-v)
    assert D.gcd(miss)==1,('exterior-before-a',perm)
    assert N(K(1)/2),('pivot-degeneration',perm)
    Zx=N-D*x;Zy=N-D*y;Zv=N-D*v;Zt=N-D*t
    Qp=(Zy*(-2*Bd*(y-v))+chi*Zx*(-2*Be*(x-v)))/(t-v)
    bcV=Gv*(bc*v)
    M=[[bcV,-chi/y,P0(-1/x)], [bcV*v,-chi,P0(-1)], [Hc,ONE,ONE]]
    Dm=det3(M)
    assert Dm==T**2*(2*T-1)*(-2*bc*v*(x-v)*(y-v)*(x-y)/x**2)
    cof=[[(-1)**(i+j)*det2([[M[k][l] for l in range(3) if l!=i]
                                    for k in range(3) if k!=j]) for j in range(3)] for i in range(3)]
    R.pp.cache_clear();R.factors=dict(chi=chi,Aa=Aa,Gv=Gv,Hc=Hc,D=D,Zv=Zv,Zx=Zx,Zy=Zy,Zt=Zt,Qp=Qp,Dm=Dm)
    tau=R(T);z=R.of(N,'D')
    hc=R.of(Hc,'Gv');hd=R.of(-bd*y*y,'chi');he=R(-be*x*x)
    invhc=R.of(Gv,'Hc');invhd=R(chi/(-bd*y*y));invhe=R(1/(-be*x*x))
    zh=R.of(-Zt*chi*kq,'Qp')
    E=lambda s:s/3+tau*(2*y/(3*x)-1)*(s-x)
    ss=dict(C=R(v),H=R(t),R=R(t),I=z,D=R(y),E=R(x))
    hh=dict(C=1,H=0,R=1,I=1,D=1,E=1)
    bb=dict(C=invhc*bc,H=R(bq),R=R(0),I=R(0),D=invhd*bd,E=invhe*be)
    ga={i:(bb[i]*s**2+hh[i])/2 for i,s in ss.items()}
    norm=dict(C=hc,H=R(1),D=hd,E=he)
    L0=tau*y*y/(4*x)
    def sel(NC):
        pts=dict(C=(v,'Zv'),D=(y,'Zy'),E=(x,'Zx'))
        if not NC:del pts['C']
        Z=dict(C=R(0),H=zh,R=R(1))
        dd=R.of(-D**len(pts),tuple(name for _,name in pts.values()))
        for i,(f,k) in pts.items():
            D0=prod(((t-g)/(f-g) for j,(g,_) in pts.items() if j!=i),start=K(1))
            Z[i]=R.of(-Zt*D0,k)
            dd*=R(t-f)
        Z['I']=dd
        return Z
    Z6=sel(True);Z7=sel(False)
    def trace(fs,Z):return sum((R(u)*v for u,v in zip(fs,[Z['C']*invhc,zh,Z['D']*invhd,Z['E']*invhe])),R(0))
    f6={j:norm[j]*trace(fs,Z6) for j,fs in F6.items()}
    f7={j:norm[j]*trace(fs,Z7) for j,fs in F7.items()}
    aDc=(bb['C']*R(v**3/3)+E(R(v))-ga['C']*x)*R.of(-y/(y-x),'chi')
    aEc=(ga['C']-bb['D']*y*aDc)*(-x)
    assert not aDc+aEc-tau*(v-x)
    aEd=ga['D']*(-x)
    def calc(order,edge):
        A={(i,j):R(0) for i in ss for j in ss}
        for n,(i,j) in enumerate(((1,0),(2,0),(2,1))):A[order[i],order[j]]=R(int(edge==n))
        for j in order:
            s=ss[j]
            values=[ga[j],bb[j]*s**3/3+E(s)*hh[j],tau*hh[j]*(s-x)]
            for i in order:
                if A[i,j]:
                    values[0]-=bb[i]*ss[i]
                    values[1]-=bb[i]*ss[i]**2
                    values[2]-=hh[i]
            for i,h in enumerate('CDE'):
                reads=sum((R.of(g,'Dm')*u for g,u in zip(cof[i],values)),R(0))
                A[h,j]=reads*R(Hc) if h=='C' else reads
        A['D','C']=aDc;A['E','C']=aEc;A['E','D']=aEd
        def adv(j,Z):return sum((A[j,i]*Z[i] for i in ss),R(0))
        q={('f'+j):adv(j,Z6)-f6[j] for j in 'CHDE'}
        q.update({('g'+j):adv(j,Z7)-f7[j]-norm[j]*adj[j]*adv('C',Z7)*invhc for j in 'HDE'})
        def rd(j):
            s=ss[j]
            return sum((ga[i]*ss[i]*A[i,j] for i in ss),R(0))-ga[j]*s*s/4
        rH=rd('H')
        cC=(rd('C')-L0*(v-x))/((v-y)*(v-x))
        cR=(rd('R')+rH*zh-L0*(t-x))/((t-y)*(t-x))
        cI=(rd('I')-L0*(z-x))*R(D**2,('Zy','Zx'))
        q.update(rCI=cC-cI,rIR=cI-cR)
        return q
    return calc,list(R.factors.values())

def atp(a,w,p):
    val=0
    for c in list(a.w)[::-1]:
        val=(val*w+int(c.numer())*pow(int(c.denom())%p,-1,p))%p
    return val
def mod_poly(a,w,p):
    return nmod_poly([atp(k,w,p) for k in a.c],p)
def run(perm,orders):
    calc,guards=setup(perm)
    for o in orders:
        nmin=0 if o[-1]!='I' else 1
        ncols=4-nmin
        c=calc(o,-1);es=[calc(o,i) for i in range(nmin,3)]
        M={}
        for i in c:
            rs=[(X[i]-c[i]) for X in es]+[c[i]]
            D=Counter()
            for r in rs:D|=r.d
            M[i]=[r.cleared(D) for r in rs]
            # Remove common factors only from guarded polynomials.
            for g in guards:
                while len(g)>1 and any(M[i]):
                    qr=[e.div(g) for e in M[i]]
                    if any(r for _,r in qr):break
                    M[i]=[q for q,_ in qr]
        names=('fC','fH','gH','rCI','rIR','fD','gD','fE','gE')
        if nmin:
            for i,j in combinations(names,2):
                assert not det2([M[i][:2],M[j][:2]]),(perm,o,i,j)
            choices=[('fC','fH'),('fC','gH')]
            rows=[(k,degdrop(det2([[M[j][0],M[j][-1]] for j in k]),guards)) for k in choices]
        else:
            A=('fC','fH','gH','rIR')
            B=('fC','fH','gH','rCI') if o!='HIR' else ('fC','gH','rCI','rIR')
            rows=[(k,degdrop(det4([M[i] for i in k]),guards)) for k in (A,B)]
        assert all(g for _,g in rows),(perm,o,'zero minor')
        for wp,p in [(44,479)]:
            pp=[]
            for k,g in rows:
                try:h=mod_poly(g,wp,p)
                except ValueError:continue
                if h.degree()==g.degree():pp.append((k,h))
            for j,(k,g) in enumerate(pp):
                for kk,h in pp[:j]:
                    if g.gcd(h).degree()==0:
                        print('PASS', ''.join(map(str,perm)),o,'degrees',g.degree(),h.degree(),
                              'place',wp,p,k,kk,flush=True);break
                else:continue
                break
            else:continue
            break
        else:
            raise AssertionError((perm,o,"residual Sylvester determinant vanished"))
    R.pp.cache_clear()

if __name__=="__main__":
    for perm in orbits():run(perm,['IHR','IRH','HIR','HRI','RIH','RHI'])
