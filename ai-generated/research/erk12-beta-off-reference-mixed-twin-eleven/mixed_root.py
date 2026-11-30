"""Exact scalar gate for the mixed physical repeated d2 receiver."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-beta-off-reference-full-pa'))
from scalar_pa import *

def fixed(C):
    x=certify()if C is I.box else construction([mp.mpf(k)for k in CENT],C,True)
    rr=[C(bracket(JP,QF(a,100),QF(b,100),250))for a,b in [(8,9),(26,27),(73,74),(91,92)]]
    W=list(map(C,[QF(str(v))for v in co(wm(D,lambda p:sum(v/Q((j+1)*(j+2))for j,v in enumerate(co(p)))))]))
    ep=C(QF(1,2))
    r=[];J4=x['j']
    for i,a in enumerate(rr):
        d=2*(a-ep)/((1-a)*(a-x['x'])*(a-x['y'])*ev(W,a)*ev(deriv(J4),a))
        r.append(xy(nod([q for j,q in enumerate(rr)if j!=i]),d))
    return dict(x=x,rr=rr,W=W,r=r)

def core(v,a,l,f,br,deep=False,L=QF(1,10)):
    X,rr,W,R=[f[k]for k in ('x','rr','W','r')]
    d0,d1,J4=X['d0'],X['d1'],X['j']
    z=v*0;o=z+1
    s0=-J4[3];e2=J4[2];j1=ev(J4,1)
    g=(1+3*l)/(1-a)
    m=l*(1-a)/((1-v)*(1+2*l)-3*l*(1-a))
    rho=g*(1+3*m)/(1-v)
    AA=(g*(1+1/(2*l))/(1-a)+rho)/(1-v)
    u2=g+rho*(v-s0);u1=1+(v+a)*u2-rho*v*a+rho*e2-(g-rho*a)*s0
    M=[AA*j1-u1-u2-rho,u1,u2,rho]
    R0=[z]*4
    for rr0,p in zip(rr,R,strict=True):R0=add(R0,xy(p,ev(M,rr0)))
    sc=-ev(J4,d0)/ev(R0,d0)
    C4=add(J4,xy(R0,sc))
    F0=ev(C4,d1)
    q0,rem=pdiv(C4,nod([d0,d1]))
    s=q0[1]**2-4*q0[0];i=s.sqrt()if isinstance(s,(AD,I))else mp.sqrt(s)
    rt=[(-q0[1]+u*i)/2 for u in (-1,1)]
    q,d=rt[1-br],rt[br]
    def vector(x):
        y=-ev(M,x)/ev(J4,x)
        return [y,(1+2*x)*y/3+2*rho/3,(1+2*x+3*x*x)*y/6+g/2+rho*(z+QF(1,3)+(v+x)/2)]
    moments=[2*AA,2*(AA-rho),2*(AA-g-rho*(1+v))]
    F1=dot(cross(moments,[o,q,q*q]),vector(d))
    if not deep:return [F0,F1]
    Z=add(mul(nod([v,a]),M),xy(mul([g-rho*a,rho],J4),-1))
    lv=z+L
    pe=(j1-lv*(ev(deriv(Z),o)-g*ev(deriv(J4),o)/(2*l)))/ev(Z,o)
    P2=[lv+1-pe,pe-2,o]
    rd=P2[1]**2-4*P2[0];s=rd.sqrt()if isinstance(rd,(I,AD))else mp.sqrt(rd)
    b,t=(-P2[1]-s)/2,(-P2[1]+s)/2
    P3=mul([-a,1],P2);P4=mul([-v,1],P3)
    K=[g*lv/(2*l)-1,o]
    G=add(K,add(xy(P2,g),xy(P3,rho)))
    r2=xy(add(mul(P4,M),xy(mul(G,J4),-1)),2)
    L3=[r2[0],r2[1]+2*r2[0],r2[2]+2*r2[1]+3*r2[0]]
    wt=[2*ev(M,x)/((1-x)*(x-d)*ev(deriv(J4),x))for x in rr]
    m2=[sum(w*r**j for r,w in zip(rr,wt,strict=True))for j in range(4)]
    p2=det([m2[:3],m2[1:],[o,q,q*q]])
    p3=moments[0]*moments[2]-moments[1]**2
    return dict(C4=C4,x=X,v=v,a=a,b=b,t=t,d2=q,d3=d,scale=sc,M=M,K=K,G=G,P2=P2,P3=P3,P4=P4,L3=L3,
                mu=m,lam=l,g=g,rho=rho,Ap=AA,roughpivot=p3,d2pivot=p2)

PARAM=["43/50","1","1/40"]
CENTRE=[
 '-0.5162934689233639542927753321791235963449111296647202353398004059099655280777953611963685',
 '0.367242879628339978487490958981980358117933502506290258603626142342712503072458072006742',
]
def center(v,br,a,l):
    mp.mp.dps=95; f=fixed(fq_m);v=mp.mpf(v)
    rt=mp.findroot(lambda a,l:core(v,a,l,f,br),[mp.mpf(a),mp.mpf(l)],
                        tol=mp.mpf('1e-86'),maxsteps=35)
    print('Root center',[mp.nstr(t,88)for t in rt],flush=True)
    p=core(v,*rt,f,br,True)
    print('Clock/split values',[(k,mp.nstr(p[k],15))for k in ('d2','d3','b','t','scale','roughpivot','d2pivot')],flush=True)
    return rt
def certify_mixed():
    v,br,L=QF(PARAM[0]),int(PARAM[1]),QF(PARAM[2])
    f=fixed(I.box);c=list(map(QF,CENTRE));rr=QF(1,2**114);bb=[I(v-rr,v+rr)for v in c]
    def lift(g):
        if isinstance(g,dict):return {k:lift(a)for k,a in g.items()}
        if isinstance(g,list):return [lift(x)for x in g]
        return AD(g)
    fa=lift(f)
    def jet(z):return core(AD(v),AD(z[0],[1,0,0]),AD(z[1],[0,1,0]),fa,br)
    Fc,Fb=jet(c),jet(bb);mid=lambda x:(x.lo+x.hi)/2;mag=lambda x:max(abs(x.lo),abs(x.hi))
    A=[[mid(g)for g in x.g[:2]]for x in Fc]
    da=A[0][0]*A[1][1]-A[1][0]*A[0][1];assert da
    B=[[A[1][1]/da,-A[0][1]/da],[-A[1][0]/da,A[0][0]/da]]
    sh=max(mag(dot(g,[r.v for r in Fc]))for g in B)
    ga=max(sum(mag(int(i==j)-sum(a*r.g[j]for a,r in zip(u,Fb,strict=True)))for j in range(2))for i,u in enumerate(B))
    assert sh<rr/1000 and ga<QF(1,2**72)
    print('Exact mixed 2×2 displacement/radius and gain:',float(sh/rr),float(ga),flush=True)
    q=core(I(v),*bb,f,br,True,L=L)
    clocks=[I(0),I(1),I(QF(1,2)),*[q['x'][i]for i in ('x','y','d0','d1')],*[q[i]for i in ('d2','d3','v','a','b','t')],*f['rr']]
    assert all((a-b).sign()for i,a in enumerate(clocks)for b in clocks[:i])
    assert all(q[k].sign()for k in ('scale','lam','mu','g','rho','Ap','roughpivot','d2pivot'))
    print('Guarded mixed exact physical clocks',[(k,q[k].show())for k in ('d2','d3','v','a','b','t')],flush=True)
    return q

if __name__=='__main__':
    if '--center'in sys.argv:
        _,_,v,b,a,l=sys.argv;center(v,int(b),a,l)
    else:certify_mixed()
