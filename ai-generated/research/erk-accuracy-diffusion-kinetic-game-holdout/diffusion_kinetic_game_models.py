#!/usr/bin/env python3
"""Periodic unstable-diffusive flow, nonlocal kinetic transport, and simplex game."""
import sympy as S
from analytic_program import Ops
NX=5;NV=3;NK=8
# Exact discrete E=-D0(-Delta+11^T/N)^(-1) for five periodic cells.
ECOEFF=(0,-3,-1,1,3)
PAY=((2,-1,-1),(-2,3,-1),(0,-2,2))
def lap(v):
    n=len(v);return tuple(v[(i+1)%n]-2*v[i]+v[(i-1)%n]for i in range(n))
def d0(v):
    n=len(v);return tuple((v[(i+1)%n]-v[(i-1)%n])/2 for i in range(n))
def vp_e(y,R):
    rho=tuple(sum(y[i*NV:(i+1)*NV])for i in range(NX))
    return tuple(sum(R(a,10)*rho[(i+j)%NX]for j,a in enumerate(ECOEFF)if a)for i in range(NX))
def field(key,t,y,o):
    R=o.R
    if key=='kuramoto-sivashinsky-periodic':
        u=tuple(y);a=d0(u);b=d0(tuple(v*v for v in u));v=lap(u);w=lap(v)
        return tuple(-R(1,3)*(x*z+q)-v0-w0 for x,z,q,v0,w0 in zip(u,a,b,v,w))
    if key=='finite-kinetic-poisson':
        ef=vp_e(y,R);a=tuple(tuple(y[i*NV:(i+1)*NV])for i in range(NX));z=[]
        for i in range(NX):
            f=(0,ef[i]*(a[i][0]+a[i][1])/2,ef[i]*(a[i][1]+a[i][2])/2,0)
            for j in range(NV):
                z.append(-(j-1)*(a[(i+1)%NX][j]-a[(i-1)%NX][j])/2-(f[j+1]-f[j]))
        return tuple(z)
    if key=='bilinear-game-replicator':
        x,y=tuple(y[:3]),tuple(y[3:])
        ay=tuple(sum(R(PAY[i][j],4)*y[j]for j in range(3)if PAY[i][j])for i in range(3))
        atx=tuple(sum(R(PAY[i][j],4)*x[i]for i in range(3)if PAY[i][j])for j in range(3))
        g=sum(a*b for a,b in zip(x,ay))
        return tuple(a*(b-g)for a,b in zip(x,ay))+tuple(a*(g-b)for a,b in zip(y,atx))
    raise KeyError(key)
def qs(s):return [str(S.Rational(x))for x in s.split()]
def positive(names):return [dict(label=f'{a} positive',const='0',terms=[[i,'1']])for i,a in enumerate(names)]
def specs():
    names=[f'u{i}'for i in range(NK)]
    yield dict(id='kuramoto-sivashinsky-periodic',primary=True,domain='numerical PDE and pattern-forming dynamics',subtype='competition of unstable long waves and dissipative short waves with conservative nonlinear advection',
      source=['https://doi.org/10.1137/0150045','https://doi.org/10.1063/5.0237476','https://pmc.ncbi.nlm.nih.gov/articles/PMC5897757/'],
      why='Periodic KS equation u_t+u u_x+u_xx+u_xxxx=0, e.g. equation (1) in the attractor paper. Independently choose an eight-cell unit-spacing periodic centered semidiscretization with energy-conserving skew split of the quadratic advection. This is a finite ODE IVP, not a claimed PDE-converged or chaotic trajectory.',
      mathematical="u'=−(u*(D0 u)+D0(u²))/3−Δu−Δ²u, where D0 is skew central first difference, Δ periodic centered Laplacian; componentwise product. Exact sum(u) invariant and d(sum(u²)/2)/dt=sum((u[i+1]−u[i])²)−sum((Δu[i])²).",
      variables=names,states=[qs(z)for z in ['1/4 1/8 -1/8 -1/4 -1/8 0 1/8 0','1/2 -3/8 1/4 -1/4 3/8 -1/2 1/8 -1/8','3/4 1/4 1/2 0 -1/4 1/8 3/8 1/4']],
      regimes=['smooth mixed low modes','stronger short-mode content','nonzero mean and mixed amplitudes'],h='1/32',guards=[],duplicate_group='kuramoto-sivashinsky-periodic',
      tags=['autonomous','quadratic','semidiscrete','mixed-linear-spectrum','mass-conserved','energy-balance'])
    names=[f'f{i}_{j}'for i in range(NX)for j in range(NV)]
    yield dict(id='finite-kinetic-poisson',primary=True,domain='mathematical kinetic transport and nonlocal numerical PDEs',subtype='collisionless phase-space advection with self-consistent elliptic field elimination',
      source=['https://link.springer.com/article/10.1007/s10543-021-00853-4','https://doi.org/10.1016/j.jcp.2024.113693'],
      why='Generic 1-space/1-velocity Vlasov–Poisson conservation-law form (2024 Active Flux article eqs 28–30). Construct a deliberately tiny abstract five-by-three cell ODE: periodic spatial centered advection, no-flux finite velocity faces, exact discrete periodic Poisson elimination. No real plasma system, device parameters, instability optimization, or claim of continuum accuracy. Distinct nonlinear nonlocal field coupled to velocity transport.',
      mathematical="rho_i=Σ_j f_ij, E=−D0(−Δ+11^T/5)^−1 rho (equivalently weights (0,−3,−1,1,3)/10 in relative cell offsets); fixed velocity centers −1,0,1. f'_ij=−v_j D0_x f_ij−(G_i,j+1−G_i,j), inner faces G=E_i(f_ij+f_i,j+1)/2, outer faces zero. Exact total mass conservation; centered flux not asserted positivity preserving.",
      variables=names,states=[qs(z)for z in ['3/8 5/8 1/4 1/4 1/2 1/8 1/8 3/8 1/4 3/8 1/4 3/8 1/4 1/8 1/2',
      '1/2 3/8 1/4 1/8 1/2 3/8 3/8 3/4 1/2 1/4 1/8 1/4 1/2 1/4 3/8',
      '1/8 1 1/4 1/2 1/8 3/4 1/16 1/2 1/4 3/4 1/4 1/8 1/4 3/8 1/2']],
      regimes=['moderate positive spatial/velocity contrasts','asymmetric density modes','stronger local phase-space contrast'],h='1/32',guards=positive(names),duplicate_group='finite-kinetic-poisson',
      tags=['autonomous','quadratic','semidiscrete','nonlocal','phase-space','mass-conserved','positive-local-branch'])
    names=[f'x{i}'for i in range(3)]+[f'y{i}'for i in range(3)]
    yield dict(id='bilinear-game-replicator',primary=True,domain='computational mathematics and game dynamics',subtype='two-player multiplicative simplex saddle flow',
      source=['https://doi.org/10.1007/s13235-018-0252-z','https://homepage.univie.ac.at/josef.hofbauer/18minmax.pdf','https://pmc.ncbi.nlm.nih.gov/articles/PMC7512344/'],
      why='Hofbauer 2018, equations (1)–(2) for the two-agent zero-sum matrix replicator flow. Use a synthetic three-by-three zero-row/column-sum payoff matrix with no actual economic or biological data. The two simplex constraints are affine; a nonlinear product integral arises from the uniform interior equilibrium. Tests cubic antagonistic interaction distinct from dissipative probability gradient flow.',
      mathematical="A=((2,−1,−1),(−2,3,−1),(0,−2,2))/4; m=x^T Ay; x'_i=x_i((Ay)_i−m), y'_j=y_j(m−(A^T x)_j). On simplex mass sums 1, product of all six positive components invariant.",
      variables=names,states=[qs(z)for z in ['1/2 1/4 1/4 1/8 1/2 3/8','3/4 1/8 1/8 1/4 1/4 1/2','1/16 5/16 5/8 7/8 1/16 1/16']],
      regimes=['moderately off-equilibrium simplex','unequal first-player concentrations','near simplex boundary'],h='1/16',guards=positive(names),duplicate_group='bilinear-game-replicator',
      tags=['autonomous','cubic','simplex','bipartite','zero-sum','nonlinear-invariant'])
def generate():
    out=[];t=S.Symbol('t');o=Ops(S.Rational,S.exp,S.sqrt,S.sin,S.log)
    for m in specs():
        x=tuple(S.symbols(m['variables']));f=field(m['id'],t,x,o);m.update(dimension=len(x),equations=list(map(str,f)),aux=[],broad_domain=m['domain'])
        assert len(f)==len(x);out.append(m)
    return out
def product(v):
    z=1
    for a in v:z=z*a
    return z
def observable(key,y):
    if key=='kuramoto-sivashinsky-periodic':return sum(v*v for v in y)/2
    if key=='bilinear-game-replicator':return product(y)
    raise KeyError(key)
def invariants(key,y):
    if key in ('kuramoto-sivashinsky-periodic','finite-kinetic-poisson'):return (sum(y),)
    if key=='bilinear-game-replicator':return (sum(y[:3]),sum(y[3:]),product(y))
    raise KeyError(key)
def checks():
    o=Ops(S.Rational,S.exp,S.sqrt,S.sin,S.log);t=S.Symbol('t');x=S.symbols('u:8');f=field('kuramoto-sivashinsky-periodic',t,x,o)
    Eprime=sum(a*b for a,b in zip(x,f));balance=sum((x[(i+1)%NK]-x[i])**2 for i in range(NK))-sum(a*a for a in lap(x))
    assert S.expand(sum(f))==S.expand(Eprime-balance)==0
    x=S.symbols('u:15');f=field('finite-kinetic-poisson',t,x,o);assert S.expand(sum(f))==0
    L=S.zeros(NX,NX);D=S.zeros(NX,NX)
    for i in range(NX):
        L[i,i]=2;L[i,(i-1)%NX]=-1;L[i,(i+1)%NX]=-1;D[i,(i+1)%NX]=S.Rational(1,2);D[i,(i-1)%NX]=-S.Rational(1,2)
    E=-D*(L+S.ones(NX,NX)/NX).inv();assert all(E[i,(i+j)%NX]==S.Rational(a,10)for i in range(NX)for j,a in enumerate(ECOEFF))
    assert E* S.ones(NX,1)==S.zeros(NX,1) and L*E==-D
    x=S.symbols('u:6');f=field('bilinear-game-replicator',t,x,o);m=sum(S.Rational(PAY[i][j],4)*x[i]*x[j+3]for i in range(3)for j in range(3))
    assert S.expand(sum(f[:3])-m*(1-sum(x[:3])))==0
    assert S.expand(sum(f[3:])+m*(1-sum(x[3:])))==0
    assert S.expand(sum(S.diff(product(x),u)*v for u,v in zip(x,f)))==0
    for m in specs():
        if m['id']=='bilinear-game-replicator':
            for s in m['states']:assert sum(map(S.Rational,s[:3]))==sum(map(S.Rational,s[3:]))==1
    return dict(ksMass=True,ksEnergyBalance=True,kineticMass=True,exactDiscretePoisson=True,gameSimplex=True,gameProductInvariant=True)
