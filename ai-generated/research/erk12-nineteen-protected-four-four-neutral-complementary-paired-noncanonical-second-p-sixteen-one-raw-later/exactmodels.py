from exactbase import *
def prog(perm,pen,order):
    """The seven affine gates on the three strictly internal taps."""
    a,q,c,f,d=[roots[j] for j in perm]
    hon=dict(C=c,B=f,D=d,H=q)
    sK={j:1-i for j,i in hon.items()}
    nod=[K(0),*roots,K(1)]
    def card(j,xs):
        a=monic(x for x in xs if x!=j)
        return [v/ev(a,j) for v in a]
    LL={j:card(i,nod) for j,i in hon.items()}
    b={j:Q(sp(J(p,K(1)))) for j,p in LL.items()}
    F=monic(nod[:-1]);Fa=monic(i for i in nod if i!=a and i!=1)
    def G(i):return J(F,i)
    k={j:Q(sp((J(Fa,i)-G(i)*J(Fa,a)/G(a))/ev(Fa,a))) for j,i in hon.items()}
    ff={j:{u:Q(sp(J(p,i)-G(i)*J(p,a)/G(a))) for u,p in LL.items()} for j,i in hon.items()}
    gg={j:{u:Q(sp(J(p,i)-G(i)*(J(p,a)*(i-c)/(G(a)*(a-c))+J(p,c)*(i-a)/(G(c)*(c-a)))))
            for u,p in LL.items()} for j,i in hon.items() if j!='C'}
    gcor={j:Q(sp(G(i)*(i-a)/(G(c)*(c-a)))) for j,i in hon.items() if j!='C'}
    last='H' if pen=='D' else 'D'
    s={j:Q(sp(i)) for j,i in sK.items()}
    t=s['H'];v=s['B'];u=s['C'];D=s['D'];x=s[last];y=s[pen]
    tau=Q(T);U=Q(M);chi=1+2*tau*(y-x)/x
    E=lambda r:r/3+tau*(2*y/(3*x)-1)*(r-x)
    h={last:-b[last]*x*x,pen:-b[pen]*y*y/chi}
    av=(1-2*tau)*v+3*tau*y;gv=(1-2*tau+2*tau*(tau+1)*y/x)*v-tau*(2*tau-1)*y
    h['B']=-b['B']*v*v*av/gv
    Hv=-(U*(t-u)+k['D']*(D-u))/(k['B']*(v-u))
    Hu=-(U*(t-v)+k['D']*(D-v))/(k['C']*(u-v))
    rat=h['B']/h['D']
    z=(rat*v-Hv*D)/(rat-Hv)
    h['C']=Hu*h['D']*(D-z)/(u-z)
    m=U*h['D']*(D-z)/(t-z)
    lam=1-h['H']*k['H']/m
    s.update(I=z,R=t)
    guards=[tau,2*tau-1,chi,av,gv,rat-Hv,Hu,Hv,U,lam,1-lam,*[z-s[j] for j in 'CBDH']]
    def lag(i,xi,mesh):
        r=Q(1)
        for k,a in mesh.items():
            if k!=i:r*=(xi-a)/(mesh[i]-a)
        return r
    def sel(keys):
        ms={j:s[j] for j in keys}
        return {j:lam if j=='R' else 1-lam if j=='H' else -lag(j,t,ms) if j in ms else Q(0) for j in s}
    Z6=sel('ICBD');Z7=sel('CBD')
    def trace(ff,Z):return sum(ff[j]*Z[j]/h[j] for j in hon)
    f6={j:h[j]*trace(F,Z6) for j,F in ff.items()}
    f7={j:h[j]*trace(F,Z7) for j,F in gg.items()}
    for guard in guards:
        assert guard
        en(guard.n)
    bb={j:b[j]/h[j] if j in hon else Q(0) for j in s}
    ga={j:(bb[j]*s[j]**2+1)/2 for j in s}
    kR=-(1-lam)/lam
    cols={j:[bb[j]*s[j],bb[j]*s[j]**2,Q(1)] for j in s}
    mat=[[cols[i][k] for i in ('B',pen,last)] for k in range(3)]
    def det(A):
        (a,b,c),(d,e,f),(g,h,i)=A
        return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
    inv3=[[(mat[(j+1)%3][(i+1)%3]*mat[(j+2)%3][(i+2)%3]-mat[(j+1)%3][(i+2)%3]*mat[(j+2)%3][(i+1)%3]) for j in range(3)] for i in range(3)]
    # Cyclic cofactors already have the right sign.
    inv3=[[v/det(mat) for v in row] for row in inv3]
    assert all(not (sum(mat[i][j]*inv3[j][k] for j in range(3))-int(i==k)) for i in range(3) for k in range(3))
    A0={(i,j):Q(0) for i in s for j in s}
    A0[last,pen]=-x*ga[pen]
    def rhs(j):return [ga[j],bb[j]*s[j]**3/3+E(s[j]),tau*(s[j]-x)]
    g0,g1,g2=rhs('B')
    A0[pen,'B']=(g1-x*g0)/((y-x)*bb[pen]*y)
    A0[last,'B']=(g0-bb[pen]*y*A0[pen,'B'])/(bb[last]*x)
    assert not A0[pen,'B']+A0[last,'B']-g2
    edge=[(order[i],order[j]) for i in range(3) for j in range(i)]
    def gates(e):
        A=dict(A0)
        for key,val in zip(edge,e):A[key]=val
        for j in order:
            rr=[v-sum(A[i,j]*cols[i][k] for i in order) for k,v in enumerate(rhs(j))]
            for i,row in zip(('B',pen,last),inv3):A[i,j]=sum(p*q for p,q in zip(row,rr))
        def adv(Z,j):return sum(A[j,i]*Z[i] for i in s)
        def rr(j,k):return sum(ga[i]*s[i]**(k-1)*A[i,j] for i in s)-ga[j]*s[j]**k/(k+2)
        def kr(j):return A['H',j]+kR*A['R',j]
        def mis(j,rf):
            points={'I':rf('I'),'D':rf('D'),'H':lam*rf('R')+(1-lam)*rf('H')}
            return rf(j)-sum(lag(i,s[j],dict(I=z,D=D,H=t))*v for i,v in points.items())
        def cub(rf):
            return sum(si*mis(j,rf)/((s[j]-z)*(s[j]-t)*(s[j]-D)) for j,si in [('C',1),('B',-1)])
        f={str(6)+j:adv(Z6,j)-f6[j] for j in 'CB'}
        f|={str(7)+j:adv(Z7,j)-h[j]*gcor[j]*adv(Z7,'C')/h['C']-f7[j] for j in 'B'}
        f|={'2'+j:mis(j,lambda m:rr(m,2)) for j in 'CB'}
        f['3_']=cub(lambda j:rr(j,3));f['k_']=cub(kr)
        return f

    zero=[Q(0)]*3;z0=gates(zero)
    col=[]
    for a in range(3):
        one=list(zero);one[a]=Q(1);g=gates(one);col.append({k:g[k]-z0[k] for k in g})
    return [(k,[col[j][k] for j in range(3)],z0[k]) for k in z0]
