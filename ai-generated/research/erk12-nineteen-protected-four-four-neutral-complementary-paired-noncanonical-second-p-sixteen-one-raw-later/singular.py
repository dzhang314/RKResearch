"""Full original six-site linear system on the singular slope."""
from exactbase import K,roots,monic,ev,J,orbits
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

def run(perm,pen):
    a,q,c,f,d1=[roots[j] for j in perm];hon=dict(C=c,B=f,H=q,D=d1)
    s={j:1-v for j,v in hon.items()}|dict(R=1-q,I=K(0))
    last='H' if pen=='D' else 'D';x,y=s[last],s[pen];t=s['H'];D=s['D'];u=s['C'];v=s['B'];z=K(0)
    nod=[K(0),*roots,K(1)]
    def card(i,nod):
        f=monic(k for k in nod if k!=i);return [j/ev(f,i) for j in f]
    L={k:card(i,nod) for k,i in hon.items()}
    b={j:J(p,K(1)) for j,p in L.items()}
    F=monic(nod[:-1]);Fa=monic(i for i in nod if i!=a and i!=1);G=lambda i:J(F,i)
    kt={j:(J(Fa,i)-G(i)*J(Fa,a)/G(a))/ev(Fa,a) for j,i in hon.items()}
    # At tau=1/2 every suffix row at C2,S,L has h=-x b Y.
    h={j:-x*b[j]*s[j] for j in ('B',pen,last)}
    m=-(h['B']*kt['B']*(v-u)*v+h['D']*kt['D']*(D-u)*D)/((t-u)*t)
    h['C']=-(h['B']*kt['B']*(v-t)*v+h['D']*kt['D']*(D-t)*D)/((u-t)*u*kt['C'])
    assert all(h.values()) and m
    mu=h['H']*kt['H']/m;lam=1-mu;assert lam and mu
    def sel(mesh):
        return {j:lam if j=='R' else mu if j=='H' else
            -ev(card(s[j],[s[i] for i in mesh]),t) if j in mesh else K(0) for j in s}
    Z6=sel('ICBD');Z7=sel('CBD')
    b1={j:b[j]/h[j] for j in hon}|dict(R=K(0),I=K(0))
    ga={j:(bb*s[j]**2+1)/2 for j,bb in b1.items()}
    f6={j:h[j]*sum(Z6[i]/h[i]*(J(P,w)-G(w)*J(P,a)/G(a)) for i,P in L.items()) for j,w in hon.items()}
    f7={j:h[j]*sum(Z7[i]/h[i]*(J(P,w)-G(w)*(J(P,a)*(w-c)/(G(a)*(a-c))+J(P,c)*(w-a)/(G(c)*(c-a)))) for i,P in L.items()) for j,w in hon.items() if j!='C'}
    cal={j:G(w)*(w-a)/(G(c)*(c-a)) for j,w in hon.items() if j!='C'}
    E=lambda w:w/3+K(1)/2*(2*y/(3*x)-1)*(w-x)
    for order in ('CRI','RCI','RIC'):
        # I is later than the raw R. These are precisely the three orders.
        full=order+'B'+pen+last
        edges=[(full[i],full[j]) for i in range(6) for j in range(i)]
        def rows(ad):
            A={edge:K(int(k==ad)) for k,edge in enumerate(edges)}
            def a(i,j):return A.get((i,j),K(0))
            def col(j,f):return sum(a(i,j)*f[i] for i in s)
            fun={j:s[j]*b1[j] for j in s};fu2={j:s[j]**2*b1[j] for j in s}
            out=[]
            for j in s:
                out.extend((col(j,fun)-ga[j],col(j,fu2)-b1[j]*s[j]**3/3-E(s[j]),sum(a(i,j) for i in s)-(s[j]-x)/2))
            def adv(j,Z):return sum(a(j,i)*q for i,q in Z.items())
            for j in 'CB':out.append(adv(j,Z6)-f6[j])
            out.append(adv('B',Z7)-h['B']*cal['B']*adv('C',Z7)/h['C']-f7['B'])
            def rr(j):return sum(ga[i]*s[i]*a(i,j) for i in s)-ga[j]*s[j]**2/4
            p2=dict(I=rr('I'),D=rr('D'),H=lam*rr('R')+mu*rr('H'))
            for j in 'CB':
                out.append(rr(j)-sum(vv*ev(card(s[i],[z,D,t]),s[j]) for i,vv in p2.items()))
            return out
        const=rows(-1);cols=[[v-w for v,w in zip(rows(k),const)] for k in range(len(edges))]
        A=list(map(list,zip(*cols)))
        rank=rk(A);aug=rk([a+[c] for a,c in zip(A,const)])
        print('PASS',''.join(map(str,perm)),pen,order,rank,aug,flush=True)
        assert aug>rank
