"""Penultimate P at 16, exterior raw at 17."""
from itertools import combinations
from math import prod
from collections import Counter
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
    D=2*T;N=(D-1)*x
    Zx=N-D*x;Zy=N-D*y;Zv=N-D*v;Zt=N-D*t
    Sd=-bd*y*y*(2*y-3*x)/(2*x)*kd;Be=be*x*x*ke/2
    Cp=(Zy*(-2*Sd*(y-t))+chi*Zx*(-2*Be*(x-t)))/(kc*(v-t))
    Qp=(Zy*(-2*Sd*(y-v))+chi*Zx*(-2*Be*(x-v)))/(t-v)
    R.pp.cache_clear()
    R.factors=dict(chi=chi,D=D,Zv=Zv,Zx=Zx,Zy=Zy,Zt=Zt,Qp=Qp,Cp=Cp)
    tau=R(T);z=R.of(N,'D')
    hd0=bd*y*y*(2*y-3*x)/x
    hc=R.of(-Cp,('chi','Zv'));hd=R.of(hd0,'chi');he=R(-be*x*x)
    invhc=R.of(-chi*Zv,'Cp');invhd=R(chi/hd0);invhe=R(1/(-be*x*x))
    zh=R.of(-Zt*chi*kq,'Qp')
    E=lambda s:x/3-tau*(s-x)/3
    assert not E(z)-x/2
    ss=dict(C=R(v),H=R(t),R=R(t),I=z,D=R(y),E=R(x))
    hh=dict(C=1,H=0,R=1,I=1,D=1,E=1)
    bb=dict(C=invhc*bc,H=R(bq),R=R(0),I=R(0),D=invhd*bd,E=invhe*be)
    ga={i:(bb[i]*s**2+hh[i])/2 for i,s in ss.items()}
    norm=dict(C=hc,H=R(1),D=hd,E=he)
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
    aEi=R(-x/2);aEd=ga['D']*(-x);aId=tau*(y-x)-aEd
    L0=(z*aId/2-ga['D']*y*y/4)/(y-x)
    fD=R.of(hd0/(bd*y*(y-x)),'chi')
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
            A['D',j]=(values[1]-x*values[0])*fD
            A['E',j]=(values[0]-bb['D']*y*A['D',j])*(-x)
            A['I',j]=values[2]-A['D',j]-A['E',j]
        A['I','D']=aId;A['E','I']=aEi;A['E','D']=aEd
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

def run(perm,orders):
    calc,guards=setup(perm)
    for o in orders:
        nmin=0 if o[-1]!='C' else 1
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
            choices=list(combinations(names[:5],2))
            rows=[(k,degdrop(det2([[M[j][i],M[j][-1]] for j in k]),guards)) for k in choices for i in range(2)]
        else:
            choices=list(combinations(names[:6],4))
            rows=[(k,degdrop(det4([M[i] for i in k]),guards)) for k in choices]
        rows=[(k,g) for k,g in rows if g]
        for i,(a,g) in enumerate(rows):
            for b,h in rows[:i]:
                if g.gcd(h)==1:
                    print('PASS', ''.join(map(str,perm)),o,'degrees',g.degree(),h.degree(),
                          'gcd 1',a,b,flush=True)
                    break
            else:continue
            break
        else:
            raise AssertionError((perm,o,"no unit pair"))
    R.pp.cache_clear()

if __name__=="__main__":
    for perm in orbits():run(perm,['CHR','CRH','HCR','HRC','RCH','RHC'])
