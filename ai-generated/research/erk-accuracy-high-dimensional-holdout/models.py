#!/usr/bin/env python3
"""Five independent benign spatial ODE mechanisms. Exact rational catalogue and separate physical RHS."""
from dataclasses import dataclass
from pathlib import Path
from collections import defaultdict
import json,math,hashlib
import gmpy2 as G
Q=G.mpq
BASE=Path(__file__).resolve().parent

@dataclass
class Case:
    id:str
    domain:str
    subtype:str
    source:list
    continuum:str
    discrete:str
    params:dict
    x0:list
    h:object
    rows:list  # per-component polynomial, time is index d
    @property
    def d(self): return len(self.x0)
    @property
    def time(self): return any(self.d in j for row in self.rows for j in row)
    def manifest(self):
        return dict(id=self.id,broad_domain=self.domain,subtype=self.subtype,
                    source=self.source,continuum=self.continuum,discrete=self.discrete,
                    parameters=self.params,dimension=self.d,explicitTime=self.time,
                    x0=list(map(str,self.x0)),h=str(self.h),horizon=str(8*self.h),
                    monomials=[[[str(v),list(k)] for k,v in sorted(r.items()) if v] for r in self.rows])

def add(R,i,c,*js):
    k=tuple(sorted(js)); c=Q(c)
    R[i][k]=R[i].get(k,Q(0))+c
    if not R[i][k]:del R[i][k]

def wave(N,k,phi=0):
    # Freeze rationalized samples; not numerical source parameters or independent variants.
    return [Q(round(256*math.cos(2*math.pi*(k*i+phi)/N)),256) for i in range(N)]

def fractional():
    n=48;R=[{} for i in range(n)]
    for i in range(n):
        for j in range(n):
            if j==i:continue
            D=min((i-j)%n,(j-i)%n)
            a=Q(1,4*D*D-1)
            add(R,i,a,j,j);add(R,i,-a,i,i)
    u,v=wave(n,1),wave(n,7,3)
    x=[1+u[i]/4+v[i]/16+Q((i*13)%7-3,112) for i in range(n)]
    return Case('fractional-nonlinear-porous-ring','nonlocal diffusion','nonlocal quadratic porous flux',
      ['https://doi.org/10.1002/CPA.21408','https://arxiv.org/abs/1608.08913'],
      'Fractional porous-medium equation with m=2 on its positive branch; use a nonlocal distance kernel.',
      'Finite periodic lattice; u_i\' = sum_{j != i} (u_j^2-u_i^2)/(4 dist_ring(i,j)^2-1). '
      'Nearest-image truncation of the rational s=1/2 discrete kernel (constant absorbed into time), not a claim of exact continuum fractional-Laplacian discretization.',
      dict(N=n,kernel='1/(4*d^2-1)',normalization='dimensionless'),x,Q(1,8),R)

def thermoelastic():
    n=32;d=3*n;t=d;R=[{} for i in range(d)]
    m=wave(n,3,2);src=[(m[(i+1)%n]-m[(i-1)%n])/32 for i in range(n)]
    for i in range(n):
        l=(i-1)%n;r=(i+1)%n
        add(R,i,1,n+i)
        add(R,n+i,16,l);add(R,n+i,16,r);add(R,n+i,-32,i)
        add(R,n+i,1,2*n+l);add(R,n+i,-1,2*n+r)
        add(R,2*n+i,1,2*n+l);add(R,2*n+i,1,2*n+r);add(R,2*n+i,-2,2*n+i)
        add(R,2*n+i,1,2*n+i,n+l);add(R,2*n+i,-1,2*n+i,n+r)
        add(R,2*n+i,src[i],t);add(R,2*n+i,src[i],t,t)
    u,w,z=wave(n,2),wave(n,5,2),wave(n,1,3)
    x=[u[i]/8+w[i]/64 for i in range(n)]+[w[i]/8+Q((7*i)%5-2,160) for i in range(n)]+[1+z[i]/8+u[i]/16 for i in range(n)]
    return Case('forced-nonlinear-thermoelastic','coupled wave and diffusion','nonlinear thermoelastic energy exchange',
      ['https://www.sciencedirect.com/science/article/abs/pii/S0362546X21002777','https://doi.org/10.1007/s00526-025-03170-8'],
      'u_tt=u_xx-mu theta_x; theta_t=kappa theta_xx-mu theta (u_t)_x+S(x,t). '
      'Nonlinear thermoelastic coupling, with an illustrative explicit-time spatial redistribution of heat.',
      'Periodic N-point ring, dx=1/4. D0=(right-left)/(2 dx), Delta=(right+left-2 self)/dx^2. '
      'u\'=v, v\'=Delta u-(1/2)D0 theta, theta\'=(1/16)Delta theta-(1/2)theta*D0 v+S_i(t), '
      'S_i(t)=src_i(t+t^2); src has zero sum.',
      dict(N=n,dx='1/4',mu='1/2',kappa='1/16',source=list(map(str,src))),x,Q(1,16),R)

def broadwell():
    nx,ny=8,6;n=nx*ny;d=4*n;R=[{} for i in range(d)]
    idx=lambda v,x,y:v*n+(y%ny)*nx+(x%nx)
    velocity=[(1,0),(0,1),(-1,0),(0,-1)]
    for v,(vx,vy) in enumerate(velocity):
        for y in range(ny):
            for x in range(nx):
                i=idx(v,x,y);E,N,W,S=(idx(j,x,y)for j in range(4))
                add(R,i,2,idx(v,x-vx,y-vy));add(R,i,-2,i)
                a=Q(1,2) if v%2==0 else Q(-1,2)
                add(R,i,a,N,S);add(R,i,-a,E,W)
    w0=wave(nx,1);w1=wave(ny,1,1)
    x=[Q(1,2)+Q(v+1,16)+w0[x]/16+w1[y]/24+Q((3*x+5*y+v)%7-3,168)
       for v in range(4)for y in range(ny)for x in range(nx)]
    return Case('planar-four-velocity-broadwell','kinetic transport','four-velocity advection and quadratic exchange',
      ['https://doi.org/10.1063/1.1711368',
       'https://pisrt.org/psr-press/journals/oma/volume-9-2025-issue-2/existence-and-uniqueness-of-classical-solution-to-the-initial-boundary-value-problem-for-the-unsteady-general-planar-broadwell-model-with-four-velocities/'],
      'Planar Broadwell gas: cardinal velocities and reversible exchange of opposite velocity pairs.',
      'Two-dimensional periodic nx*ny mesh, dx=dy=1/2, first-order upwind spatial transport; '
      'collision Q=(f_N f_S-f_E f_W)/2, signs +,-,+,-. No shocks or rarefied-gas application optimization.',
      dict(nx=nx,ny=ny,dx='1/2',dy='1/2',velocity=velocity,collision='1/2',
           layout='velocity, y, x'),x,Q(1,16),R)

def kramers():
    nx,nv=8,9;d=nx*nv;t=d;R=[{} for i in range(d)]
    p0=[Q(x,16) for x in (2,1,0,-1,-2,-1,0,1)]
    p1=[Q(x,32) for x in (1,-1,-2,-1,1,2,3,1)]
    force=lambda p:[-(p[(i+1)%nx]-p[(i-1)%nx])/2 for i in range(nx)]
    F0,F1=force(p0),force(p1)
    idx=lambda i,j:(i%nx)*nv+j
    for i in range(nx):
        for j in range(nv):
            v=Q(j-4,2)
            if v: add(R,idx(i,j),abs(v),idx(i-(1 if v>0 else -1),j));add(R,idx(i,j),-abs(v),idx(i,j))
        for j in range(nv-1):
            a,b=idx(i,j),idx(i,j+1)
            vf=Q(2*j-7,4);drift=F0[i]-vf/4
            # face J=(drift+F1_i*t)(f_a+f_b)/2 - (f_b-f_a)/2; dx_v=1/2.
            for dst,sgn in [(a,-2),(b,2)]:
                add(R,dst,sgn*(drift+1)/2,a)
                add(R,dst,sgn*(drift-1)/2,b)
                add(R,dst,sgn*F1[i]/2,t,a)
                add(R,dst,sgn*F1[i]/2,t,b)
    w=wave(nx,2,1);g=(5,12,28,47,60,47,28,12,5)
    x=[Q(g[j],64)*(1+w[i]/8+Q((i+3*j)%5-2,96)) for i in range(nx)for j in range(nv)]
    total=sum(x);x=[v/total for v in x]
    return Case('driven-kinetic-fokker-planck','kinetic diffusion','time-dependent velocity drift and diffusion',
      ['https://perso.ens-lyon.fr/jean-christophe.mourrat/hypo.pdf','https://pmc.ncbi.nlm.nih.gov/articles/PMC11941368/'],
      'Deterministic underdamped Kramers/Fokker-Planck equation for Brownian particles in a driven potential.',
      'Periodic x, truncated v with zero outer velocity flux. dx=1, dv=1/2, velocity centers -2,-3/2,...,2. '
      'Upwind x-transport; centered velocity-face drift plus diffusion, gamma=D=1/4. '
      'Force is the centered difference of the sampled potential p0+t p1. '
      'All face contributions cancel exactly in the total mass.',
      dict(nx=nx,nv=nv,dx='1',dv='1/2',gamma='1/4',D='1/4',
           potential0=list(map(str,p0)),potential1=list(map(str,p1)),
           force0=list(map(str,F0)),force1=list(map(str,F1))),x,Q(1,8),R)

def modes(K):
    M=[(i,j)for i in range(-K,K+1)for j in range(-K,K+1)if i or j]
    P=[k for k in M if k[0]>0 or (k[0]==0 and k[1]>0)]
    return M,P

def navier():
    K=3;M,P=modes(K);d=2*len(P);t=d;R=[{} for i in range(d)]
    lookup={k:2*i for i,k in enumerate(P)}
    loc=lambda k:(lookup[k],1) if k in lookup else (lookup[(-k[0],-k[1])],-1)
    for k in P:
        i=lookup[k];kk=k[0]**2+k[1]**2
        add(R,i,Q(-kk,8),i);add(R,i+1,Q(-kk,8),i+1)
        for l in M:
            m=(k[0]-l[0],k[1]-l[1])
            if m in M:
                cross=l[0]*m[1]-l[1]*m[0]
                if not cross:continue
                a=Q(-cross,l[0]**2+l[1]**2);j,s=loc(l);z,w=loc(m)
                add(R,i,a,j,z);add(R,i,-a*s*w,j+1,z+1)
                add(R,i+1,a*w,j,z+1);add(R,i+1,a*s,j+1,z)
    i=lookup[(1,0)];add(R,i,Q(1,32));add(R,i,Q(1,32),t,t)
    add(R,lookup[(1,1)]+1,Q(1,64),t)
    x=[]
    for i,k in enumerate(P):
        n=k[0]**2+k[1]**2
        x.extend([Q((i*5)%9-4,8*n),Q((i*3)%11-5,16*n)])
    return Case('forced-vorticity-fourier-galerkin','nonlocal incompressible flow','vorticity-streamfunction spectral convolution',
      ['https://epubs.siam.org/doi/10.1137/0730032','https://doi.org/10.1137/110834901'],
      'Two-dimensional incompressible Navier-Stokes vorticity equation on the periodic square, with smooth time-dependent imposed body forcing.',
      'Fourier-Galerkin square cutoff K=3 (zero mean, conjugate pairs, 48 real states). nu=1/8. '
      'For k != 0: omega_k\'=-nu |k|^2 omega_k - sum_{l+m=k} (l_x m_y-l_y m_x) omega_l omega_m/|l|^2+g_k(t). '
      'The forcing on positive modes is g_(1,0)=(1+t^2)/32, g_(1,1)=i*t/64. '
      'No aliasing of out-of-cutoff sums, not a continuum convergence experiment.',
      dict(K=K,nu='1/8',modes=[list(k)for k in P],layout='real,imag for each listed positive mode'),x,Q(1,8),R)

def load():return [fractional(),thermoelastic(),broadwell(),kramers(),navier()]

def poly_evaluate(sp,t,x):
    z=list(x)+[t];r=[]
    for row in sp.rows:
        r.append(sum((v*math.prod(z[j] for j in k)for k,v in row.items()),Q(0)))
    return r

def physical(sp,t,u,exact=False):
    """Independent stencil/flux/convolution implementation; backend exact Q or binary64."""
    C=Q if exact else lambda n,d=1:n/d
    p=sp.params;out=[]
    if sp.id=='fractional-nonlinear-porous-ring':
        n=p['N'];z=[a*a for a in u]
        for i in range(n):
            f=0
            # use positive/negative offsets rather than distance matrix.
            for d in range(1,n//2):
                f+=(z[(i+d)%n]+z[(i-d)%n]-2*z[i])*C(1,4*d*d-1)
            f+=(z[(i+n//2)%n]-z[i])*C(1,n*n-1)
            out.append(f)
    elif sp.id=='forced-nonlinear-thermoelastic':
        n=p['N'];a=u[:n];v=u[n:2*n];th=u[2*n:]
        src=[C(x)if exact else float(Q(x))for x in p['source']]
        grad=lambda y,i:2*(y[(i+1)%n]-y[(i-1)%n])
        lap=lambda y,i:16*(y[(i+1)%n]+y[(i-1)%n]-2*y[i])
        out=list(v)+[lap(a,i)-grad(th,i)/2 for i in range(n)]+[
            lap(th,i)/16-th[i]*grad(v,i)/2+src[i]*(t+t*t)for i in range(n)]
    elif sp.id=='planar-four-velocity-broadwell':
        nx,ny=p['nx'],p['ny'];n=nx*ny;out=[0]*len(u)
        idx=lambda v,x,y:v*n+(y%ny)*nx+(x%nx)
        for y in range(ny):
            for x in range(nx):
                e,nr,w,s=[u[idx(v,x,y)]for v in range(4)]
                q=(nr*s-e*w)*C(1,2)
                for v,(vx,vy) in enumerate(p['velocity']):
                    i=idx(v,x,y)
                    out[i]=2*(u[idx(v,x-vx,y-vy)]-u[i])+q*(1 if v%2==0 else -1)
    elif sp.id=='driven-kinetic-fokker-planck':
        nx,nv=p['nx'],p['nv'];out=[0]*len(u)
        f0=[C(x)if exact else float(Q(x))for x in p['force0']]
        f1=[C(x)if exact else float(Q(x))for x in p['force1']]
        idx=lambda i,j:(i%nx)*nv+j
        for i in range(nx):
            F=f0[i]+t*f1[i]
            J=[0]
            for j in range(nv-1):
                a,b=u[idx(i,j)],u[idx(i,j+1)]
                v=C(2*j-7,4)
                J.append((F-v/4)*(a+b)/2-(b-a)/2)
            J.append(0)
            for j in range(nv):
                v=C(j-4,2)
                x=idx(i,j)
                adv=abs(v)*(u[idx(i-(1 if v>0 else -1),j)]-u[x])
                out[x]=adv+2*(J[j]-J[j+1])
    elif sp.id=='forced-vorticity-fourier-galerkin':
        M,P=modes(p['K']);omega={}
        for j,k in enumerate(P):
            a,b=u[2*j:2*j+2];omega[k]=(a,b);omega[-k[0],-k[1]]=(a,-b)
        for k in P:
            # independently compute convolution via complex-pair stream-function velocities.
            a,b=omega[k];g0=-(k[0]**2+k[1]**2)*a/8;g1=-(k[0]**2+k[1]**2)*b/8
            for l,wl in omega.items():
                m=(k[0]-l[0],k[1]-l[1])
                if m not in omega:continue
                norm=l[0]**2+l[1]**2;w=omega[m]
                # u_l = -i*l_perp*omega_l/|l|^2, grad omega_m = i*m*omega_m.
                for ax,beta in [(0,-l[1]),(1,l[0])]:
                    vr=(beta*wl[1]/norm,-beta*wl[0]/norm)
                    gr=(-m[ax]*w[1],m[ax]*w[0])
                    g0-=vr[0]*gr[0]-vr[1]*gr[1]
                    g1-=vr[0]*gr[1]+vr[1]*gr[0]
            if k==(1,0):g0+=(1+t*t)/32
            if k==(1,1):g1+=t/64
            out.extend([g0,g1])
    else:raise ValueError(sp.id)
    return out

def invariant_checks(S):
    report=[]
    for s in S:
        t=Q(3,16)
        x=[a+Q((i*19)%17-8,257)for i,a in enumerate(s.x0)]
        v=poly_evaluate(s,t,x);w=physical(s,t,x,True)
        assert v==w,(s.id,next((i,a,b)for i,(a,b)in enumerate(zip(v,w))if a!=b))
        rec=dict(id=s.id,dimension=s.d,explicitTime=s.time,terms=sum(map(len,s.rows)),
                 uniqueMonomials=len({k for row in s.rows for k in row}),exactPhysicalCheck=True)
        if s.id.startswith('fractional'):
            assert sum(v)==0 and sum(a*b for a,b in zip(x,v))<0
            rec.update(mass=True,quadraticDissipation=True)
        elif 'thermoelastic' in s.id:
            n=s.params['N'];u=x[:n];vel=x[n:2*n]
            drift=sum(vel[i]*v[n+i]+16*(u[(i+1)%n]-u[i])*(vel[(i+1)%n]-vel[i])+v[2*n+i]for i in range(n))
            assert drift==0
            rec.update(totalEnergy=True)
        elif 'broadwell' in s.id:
            n=s.params['nx']*s.params['ny']
            assert sum(v)==0 and sum(v[:n])==sum(v[2*n:3*n]) and sum(v[n:2*n])==sum(v[3*n:])
            rec.update(mass=True,momentum=True)
        elif 'fokker-planck' in s.id:
            assert sum(v)==0;rec.update(mass=True)
            # Offdiagonal coefficients of actual time-dependent finite-volume generator nonnegative
            # throughout every examined interval, not just the initial state.
            for r in range(s.d):
                for j in range(s.d):
                    if r==j:continue
                    c=s.rows[r].get((j,),Q(0));ct=s.rows[r].get((j,s.d),Q(0))
                    assert min(c-2*s.h*ct,c+10*s.h*ct)>=0,(r,j,c,ct)
            rec.update(generatorPositive=True)
        elif 'fourier' in s.id:
            M,P=modes(s.params['K']);nl=list(v)
            for i,k in enumerate(P):
                k2=k[0]**2+k[1]**2
                nl[2*i]+=Q(k2,8)*x[2*i];nl[2*i+1]+=Q(k2,8)*x[2*i+1]
                if k==(1,0):nl[2*i]-=(1+t*t)/32
                if k==(1,1):nl[2*i+1]-=t/64
            assert sum(a*b for a,b in zip(nl,x))==0
            assert sum((nl[2*i]*x[2*i]+nl[2*i+1]*x[2*i+1])/(k[0]**2+k[1]**2)for i,k in enumerate(P))==0
            rec.update(nonlinearConservesEnergyAndEnstrophy=True)
        report.append(rec)
    return report

if __name__=='__main__':
    S=load();report=invariant_checks(S)
    (BASE/'catalog.json').write_text(json.dumps([s.manifest()for s in S],sort_keys=True,indent=1)+'\n')
    (BASE/'model-checks.json').write_text(json.dumps(report,sort_keys=True,indent=1)+'\n')
    print(json.dumps(report,indent=1));print('Frozen catalogue SHA256',hashlib.sha256((BASE/'catalog.json').read_bytes()).hexdigest())
