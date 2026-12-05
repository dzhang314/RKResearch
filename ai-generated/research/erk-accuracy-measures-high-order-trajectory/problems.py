"""Problem design, analytical flows and independent quadratic-series reference."""
import math,json
import gmpy2 as G
from functools import lru_cache
from fractions import Fraction
from tables import B,Q
F=G.mpfr
specs=[]
def spec(key,model,domain,y0,h,times,**tags):
    specs.append(dict(key=key,model=model,domain=domain,y0=[str(v) for v in y0],base_h=str(h),times=times,dim=len(y0),**tags))
def tag(deg,auto,dyn,stiff,structure,source,**rest):
    return dict(state_degree=deg,autonomous=auto,augmented_affine=auto and deg==1,dynamics=dyn,stiffness=stiff,structure=structure,source=source,**rest)
# Exactly specified T,s and h here are experiment design choices, not claims about standard benchmark endpoints.
for v in ['3/4','5/4']:
    spec('Kepler v='+v,'kepler','celestial mechanics',[1,0,0,v],'1/8',[2,12],**tag(None,True,'conservative regular','nonstiff','Hamiltonian, phase and invariants','DETEST D-family equations; dyadic initial orbits',v=v))
for m in ['1/4','15/16']:
    spec('Euler top m='+m,'top','rigid-body mechanics',[0,1,1],'1/4',[2,8],**tag(2,True,'conservative regular','nonstiff','two quadratic invariants; variable proximity to separatrix','Jacobi normalized Euler equations',m=m))
for k in [4,32,96]:
    spec('Kaps k='+str(k),'kaps','stiff relaxation',[1,1],'1/16',[1,4],**tag(2,True,'dissipative regular',('mild' if k==4 else 'stiff'),'nonlinear invariant slow manifold; fast transverse mode','Kaps-family manufactured stiff problem',rate=k,stress=(k==96)))
for x in [(1,1,1),(-8,8,27)]:
    spec('Lorenz '+str(x),'lorenz','atmospheric dynamics',x,'1/32',[1,4],**tag(2,True,'dissipative chaotic-parameter regime','nonstiff','sensitive trajectories; finite horizons','Lorenz 1963; classical parameters'))
for D in [(1,1,1),(1024,'1/1024',1)]:
    sc=list(map(lambda x:Q(str(x)),D));y=[str(a*b) for a,b in zip(sc,[Q(31,32),Q(1,32),Q(0)])]
    spec('SIR '+('unit-scaled' if D[0]==1024 else 'physical'),'sir','population dynamics',y,'1/4',[1,6],**tag(2,True,'conserved population, irreversible','nonstiff','positive simplex; binary component-unit change','closed SIR; control transformations',scale=[str(z) for z in D]))
spec('HIRES early transient','hires','plant physiology',[1,0,0,0,0,0,0,'57/10000'],'1/16',[1,4],**tag(2,True,'driven dissipative','stiff model; early window','eight-species nonlinear reaction; mixed scales','CWI/Bari test set HIRES; canonical initial data, truncated interval'))
for n in (32,64):
    # Periodic flux finite difference; triangular initial data resolved at both nested grids, all representable.
    u=[str(Q(1,4)+Q(2*min(i,n-i),n)+Q(1,4)*Q(2*min((2*i)%n,n-(2*i)%n),n)) for i in range(n)]
    spec('viscous Burgers N='+str(n),'burgers','fluid transport',u,('1/16' if n==32 else '1/32'),[0.25,1],**tag(2,True,'conserved mass; viscous smoothing','diffusive grid-dependent','periodic nonlinear flux; spatial coupling','method of lines, unit interval, viscosity 1/512',n=n))
for n in (12,24):
    spec('compartment cascade N='+str(n),'cascade','compartment transport',[1]+[0]*(n-1),'1/4',[1,6],**tag(1,True,'conserved mass; transient','nonstiff','nonnormal defective Jordan chain; absorbing final compartment','Poisson compartment chain',n=n))
for phase in [0,'1/2']:
    spec('DETEST A3 phase='+str(phase),'a3','periodic modulation',[1],'1/4',[2,12],**tag(1,False,'regular time-dependent growth/decay','nonstiff','linear in state but nonlinear after clock augmentation','Enright–Pryce DETEST A3 (phase zero canonical, horizons modified)',phase=str(phase)))
spec('forced Riccati','riccati','forced regulation',[1],'1/4',[1,6],**tag(2,False,'forced regular','nonstiff','time-dependent nonlinear control; analytic manufactured reference','manufactured progress from equilibrium'))
spec('Prothero-Robinson k=32','pr','stiff tracking',[1],'1/16',[1,4],**tag(1,False,'forced dissipative','stiff','exact oscillatory solution with fast transverse decay','Prothero–Robinson; chosen cos(t)',rate=32))
# Finer HIRES repeat after the coarse stress grid exceeded explicit stability limits.
specs.append(dict(next(z for z in specs if z['model']=='hires'),key='HIRES resolved repeat',base_h='1/64'))
def rat(s):
    r=Fraction(str(s));return Q(r.numerator,r.denominator)
def cast(s):return F(rat(s)) if isinstance(s,(str,int)) else F(s)
def qdef(s):
    """Each equation = sum over (rational coeff, monomial of degree 0/1/2)."""
    m=s['model'];n=s['dim'];rows=[[] for i in range(n)]
    def at(i,c,*j):rows[i].append((rat(c),j))
    if m=='lorenz':
        at(0,10,1);at(0,-10,0);at(1,28,0);at(1,-1,1);at(1,-1,0,2);at(2,1,0,1);at(2,'-8/3',2)
    elif m=='sir':
        D=[Q(x) for x in s['scale']]
        at(0,-4/D[1],0,1);at(1,4/D[0],0,1);at(1,-1,1);at(2,D[2]/D[1],1)
    elif m=='hires':
        for i,c,j in [(0,'-1.71',0),(0,'.43',1),(0,'8.32',2),(1,'1.71',0),(1,'-8.75',1),(2,'-10.03',2),(2,'.43',3),(2,'.035',4),(3,'8.32',1),(3,'1.71',2),(3,'-1.12',3),(4,'-1.745',4),(4,'.43',5),(4,'.43',6),(5,'.69',3),(5,'1.71',4),(5,'-.43',5),(5,'.69',6),(6,'-1.81',6),(7,'1.81',6)]:at(i,c,j)
        at(0,'.0007');at(5,-280,5,7);at(6,280,5,7);at(7,-280,5,7)
    elif m=='burgers':
        # central discretization d/dx (u^2/2), plus viscosity Laplacian
        for i in range(n):
            l=(i-1)%n;r=(i+1)%n;k=Q(n*n,512);w=Q(n,4)
            at(i,k,l);at(i,-2*k,i);at(i,k,r);at(i,w,l,l);at(i,-w,r,r)
    else:return None
    return rows
def rhs(s):
    m=s['model'];n=s['dim']
    if m=='kepler':
        def f(t,y):
            x,v,a,b=y;r=x*x+v*v;g=-1/(r*G.sqrt(r));return (a,b,x*g,v*g)
    elif m=='top':
        a=cast(s['m'])
        def f(t,y):x,z,w=y;return (z*w,-x*w,-a*x*z)
    elif m=='kaps':
        a=s['rate']
        def f(t,y):x,z=y;v=z*z;return (-2*x-a*(x-v),x-z-v)
    elif m=='lorenz':
        a=cast('8/3')
        def f(t,y):x,z,w=y;return (10*(z-x),x*(28-w)-z,x*z-a*w)
    elif m=='sir':
        D=[cast(v) for v in s['scale']]
        def f(t,y):
            x,z,w=[a/d for a,d in zip(y,D)];u=4*x*z;return (-D[0]*u,D[1]*(u-z),D[2]*z)
    elif m=='hires':
        c=[cast(t) for t in ['1.71','.43','8.32','.0007','8.75','10.03','.035','1.12','1.745','.69','1.81']]
        def f(t,y):
            o,a,b,d,e,g,h,i=y;q=280*g*i
            return (-c[0]*o+c[1]*a+c[2]*b+c[3],c[0]*o-c[4]*a,-c[5]*b+c[1]*d+c[6]*e,c[2]*a+c[0]*b-c[7]*d,-c[8]*e+c[1]*g+c[1]*h,c[9]*d+c[0]*e-c[1]*g+c[9]*h-q,q-c[10]*h,-q+c[10]*h)
    elif m=='burgers':
        k=cast(Q(n*n,512));v=cast(Q(n,4))
        def f(t,y):
            sq=[z*z for z in y];out=[k*(a-2*b+c)+v*(d-e) for a,b,c,d,e in zip((y[-1],*y[:-1]),y,(*y[1:],y[0]),(sq[-1],*sq[:-1]),(*sq[1:],sq[0]))];return out
    elif m=='cascade':
        def f(t,y):return [-2*y[0]]+[2*(a-b) for a,b in zip(y[:-2],y[1:-1])]+[2*y[-2]]
    elif m=='a3':
        a=cast(s['phase'])
        def f(t,y):return (y[0]*G.cos(t+a),)
    elif m=='riccati':
        def f(t,y):
            z=1/(1+t);w=z+G.sin(t);return (w*w-y[0]*y[0]-z*z+G.cos(t),)
    elif m=='pr':
        k=s['rate']
        def f(t,y):return (-G.sin(t)-k*(y[0]-G.cos(t)),)
    else:raise KeyError(m)
    return f
def exact(s,t):
    m=s['model']
    if m=='kepler':
        v=cast(s['v']);e=v*v-1;a=1/(1-e);n=1/(a*G.sqrt(a));M=n*t;E=M
        for _ in range(15):
            si,co=G.sin_cos(E);E-=(E-e*si-M)/(1-e*co)
        si,co=G.sin_cos(E);b=G.sqrt(1-e*e);w=n/(1-e*co)
        return (a*(co-e),a*b*si,-a*si*w,a*b*co*w)
    if m=='top':
        import mpmath as mp
        with mp.workprec(G.get_context().precision+32):
            u=mp.mpf(str(t));v=mp.mpf(str(cast(s['m'])));return tuple(F(mp.nstr(mp.ellipfun(k,u,v),int(mp.mp.prec*.302)+5)) for k in ('sn','cn','dn'))
    if m=='kaps':z=G.exp(-t);return (z*z,z)
    if m=='cascade':
        a=2*t;q=G.exp(-a);out=[q]
        for j in range(1,s['dim']-1):out.append(out[-1]*a/j)
        return (*out,1-sum(out))
    if m=='a3':a=cast(s['phase']);return (G.exp(G.sin(t+a)-G.sin(a)),)
    if m=='pr':return (G.cos(t),)
    if m=='riccati':return (1/(1+t)+G.sin(t),)
    raise KeyError(m)
def taylor(rows,y,h,K):
    d=len(y);co=[list(y)];pairs=set(m for row in rows for a,m in row if len(m)==2)
    for k in range(K):
        # Store scaled coefficients (step h absorbed); product convolution truncated by degree.
        cv={p:sum(co[j][p[0]]*co[k-j][p[1]] for j in range(k+1)) for p in pairs}
        cc=h/(k+1);ck=co[k]
        co.append([cc*sum(a*(cv[m] if len(m)==2 else ck[m[0]] if m else int(k==0)) for a,m in row) for row in rows])
    return tuple(map(sum,zip(*co)))
def truth(s,bits,level,degree):
    with G.context(precision=bits):
        h=cast(s['base_h'])/2;T=cast(max(s['times']));N=int(T/h);y=tuple(map(cast,s['y0']));rows=qdef(s)
        if rows is None:return [y]+[exact(s,h*i) for i in range(1,N+1)]
        rows=[[(F(a),m) for a,m in row] for row in rows];out=[y]
        for i in range(N):
            for _ in range(level):y=taylor(rows,y,h/level,degree)
            out.append(y)
        return out
