#!/usr/bin/env python3
"""Source-derived image diffusion, probability Hamiltonian and thermal phase models."""
import sympy as S
from analytic_program import Ops

NP=6;NG=4;NC=4;NS=4
EDGES=((0,1,1),(1,2,1),(2,3,1),(3,0,1),(0,2,2)) # last weight 1/2; encode inverse
def lap(x):
    n=len(x);return tuple(x[(i+1)%n]-2*x[i]+x[(i-1)%n] for i in range(n))
def differences(x):return tuple(x[(i+1)%len(x)]-x[i] for i in range(len(x)))
def pm_flux(x):return x/(1+x*x)
def field(key,t,y,o):
    R=o.R
    if key=='perona-malik-periodic':
        v=tuple(pm_flux(x) for x in differences(y))
        return tuple(v[i]-v[(i-1)%NP] for i in range(NP))
    if key=='graph-wasserstein-hamiltonian':
        r,s=y[:NG],y[NG:];dr=[0]*NG;ds=[-v for v in r]
        for i,j,den in EDGES:
            a=R(1,den);z=s[i]-s[j];f=a*(r[i]+r[j])*z/2
            dr[i]+=f;dr[j]-=f
            w=a*z*z/4;ds[i]-=w;ds[j]-=w
        return tuple(dr+ds)
    if key=='caginalp-enthalpy':
        p,u=y[:NC],y[NC:];dp=tuple(z+x-x*x*x+v for z,x,v in zip(lap(p),p,u))
        du=tuple(z-x for z,x in zip(lap(u),dp))
        return dp+du
    if key=='stefan-conservative-fv':
        w,s,heat=y[:NS],y[NS],y[NS+1];u=tuple(x/s for x in w)
        FR=-2*NS*u[-1]/s;FL=2*NS*(u[0]-1)/s;sp=-R(1,4)*FR
        F=[FL]+[NS*(u[i]-u[i-1])/s+sp*R(i,NS)*(u[i]+u[i-1])/2 for i in range(1,NS)]+[FR]
        return tuple(NS*(F[i+1]-F[i]) for i in range(NS))+(sp,-FL)
    raise KeyError(key)

def qs(s):return [str(S.Rational(v)) for v in s.split()]
def pos(ids):return [dict(label=f'coordinate {i} > 0',const='0',terms=[[i,'1']]) for i in ids]
def specs():
    yield dict(id='perona-malik-periodic',primary=True,domain='imaging mathematics and nonlinear diffusion',
      subtype='nonmonotone gradient-dependent flux on a periodic graph',
      source=['https://doi.org/10.1109/34.56205','https://www.sci.utah.edu/~gerig/CS7960-S2010/materials/Perona-Malik/PeronaMalik-PAMI-1990.pdf'],
      why='Original Perona–Malik 1990 equations (3),(7),(8),(10), and reciprocal conductivity on p. 634. Use a benign synthetic six-node periodic one-dimensional lattice, unit threshold and continuous time. The flux is rational in inter-cell differences rather than state-dependent local reaction or porous-media density.',
      mathematical="d_i=u_(i+1)−u_i, F(d)=d/(1+d²), u'_i=F(d_i)−F(d_(i−1)). Mass sum conserved; E=Σ log(1+d_i²)/2 satisfies E'=−||u'||², and (Σ u_i²/2)'=−Σ d_i²/(1+d_i²). No claim of continuum well-posedness or image quality.",
      variables=[f'u{i}' for i in range(NP)],states=[qs(s) for s in ['0 1/4 1/2 3/8 0 -1/8','0 1/8 -1/8 2 7/4 9/4','-3/2 1/2 0 3/2 -1/2 1/4']],
      regimes=['small gradients','piecewise smooth high contrast','alternating broad gradients'],h='1/32',guards=[],duplicate_group='perona-malik-periodic',
      tags=['autonomous','rational-flux','gradient-dependent-diffusion','mass-conserved','nonconvex-energy','semidiscrete'])
    yield dict(id='graph-wasserstein-hamiltonian',primary=True,domain='computational mathematics and probability geometry',
      subtype='nonseparable Hamiltonian density/phase flow on finite probability graph',
      source=['https://arxiv.org/abs/2006.09187','https://dieci.math.gatech.edu/preps/CuiDieciZhou_2020.pdf#page=5'],
      why='Cui, Dieci, Zhou eq. (2.3) with arithmetic mean mobility (Example 2.1), zero Fisher regularization and quadratic interaction energy W=||rho||²/2. Four-node graph with cycle weights one and one cross-edge weight 1/2; arbitrary regular IVPs, not optimal transport BVP or claim of positivity for all time. Density-dependent kinetic energy couples probability and conjugate phases.',
      mathematical="H=Σ_{edges} ω_ij (ρ_i+ρ_j)(S_i−S_j)^2/4+Σ ρ_i²/2. ρ'_i=Σ_j ω_ij(ρ_i+ρ_j)(S_i−S_j)/2; S'_i=−ρ_i−Σ_j ω_ij(S_i−S_j)^2/4. Density mass and H conserved exactly.",
      variables=[f'r{i}' for i in range(NG)]+[f's{i}' for i in range(NG)],
      states=[qs(s) for s in ['3/8 1/4 1/8 1/4 0 1/8 -1/8 1/4','1/8 3/8 1/16 7/16 1/2 -1/4 1/8 -1/8','1/16 3/16 1/2 1/4 1/4 -1/8 3/8 0']],
      regimes=['moderate density contrast','uneven probability and phase gradients','low first-node mass'],h='1/32',guards=pos(range(NG)),duplicate_group='graph-wasserstein-hamiltonian',
      tags=['autonomous','quadratic','Hamiltonian','density-dependent-metric','probability-simplex','mass-conserved','gauge-invariant'])
    yield dict(id='caginalp-enthalpy',primary=True,domain='materials and thermal phase transitions',
      subtype='nonisothermal phase-field order parameter coupled to conserved enthalpy',
      source=['https://mate.unipv.it/giulio/reprints/45.pdf#page=1','https://www.sciencedirect.com/science/article/pii/S1468121809002946','https://www.sciencedirect.com/science/article/abs/pii/S0898122126000349'],
      why='Caginalp phase model with classical heat flux and cubic double-well, equations (1.1),(1.2) of the first source. Four unit periodic cells. Distinct feedback of evolving temperature and latent heat on phase order parameter, not simply Allen–Cahn, Cahn–Hilliard, or Stefan sharp front.',
      mathematical="p'=Δp+p−p³+u, u'=Δu−p', with periodic centered Laplacian. Σ(p+u) conserved. E=Σ(u²/2+p⁴/4−p²/2+(p_(i+1)−p_i)²/2) satisfies E'=−Σ(p'_i)²−Σ(u_(i+1)−u_i)².",
      variables=[f'p{i}' for i in range(NC)]+[f'u{i}' for i in range(NC)],
      states=[qs(s) for s in ['-1/2 0 1/2 1/4 1/8 -1/8 1/4 0','-3/4 -1/4 3/4 1/2 1/2 -1/4 -1/8 3/8','-7/8 -3/4 7/8 3/4 0 1/8 0 -1/8']],
      regimes=['mixed small phase and temperature','thermal contrast','near two phases'],h='1/32',guards=[],duplicate_group='caginalp-enthalpy',
      tags=['autonomous','cubic','nonisothermal','semidiscrete','enthalpy-conserved','dissipative'])
    states=[]
    for s,v in [('1','7/8 5/8 3/8 1/8'),('3/2','3/4 1/2 1/4 1/8'),('3/4','7/8 3/4 1/2 1/4')]:
        ss=S.Rational(s);states.append([str(ss*S.Rational(a)) for a in v.split()]+[str(ss),'0'])
    gu=pos(range(NS+1))+[dict(label=f'cell {i} below hot-wall temperature',const='0',terms=[[NS,'1'],[i,'-1']]) for i in range(NS)]
    yield dict(id='stefan-conservative-fv',primary=False,domain='materials and thermal phase transitions',
      subtype='sharp moving boundary in conservative front-fixed coordinates',
      source=['https://doi.org/10.1137/0907017','https://onlinelibrary.wiley.com/doi/10.1155/2014/764532','https://aspvestnik.ru/0374-0641/article/view/649636'],
      why='Classical one-phase Stefan heat equation with interface determined by heat flux; front immobilization x/s(t) in Kim et al. §2. Independently choose four moving finite-volume cells with conservative transformed densities w=s u, left boundary temperature 1 and right 0; Stefan number 1/4, accumulated incoming heat. Existing stefan-moving-front family: zero new mechanism/signature credit, different spatial discretization/control, not coordinate-equivalent claim with old nodal stencil.',
      mathematical="ξ=x/s; w=s u; w_t=∂ξ(u_ξ/s+s'ξu). At interior face j, F_j=N(u_j−u_(j−1))/s+s'(j/N)(u_j+u_(j−1))/2. F_0=2N(u_0−1)/s,F_N=−2N u_(N−1)/s,s'=−F_N/4,w'_i=N(F_(i+1)−F_i),heat'=−F_0. Exact discrete balance Σw/N+4s−heat constant.",
      variables=[f'w{i}' for i in range(NS)]+['front','heat'],states=states,
      regimes=['linear-ish positive temperature','larger melted region','stronger movement and heat contrast'],h='1/256',guards=gu,duplicate_group='stefan-moving-front',
      tags=['autonomous','rational','moving-physical-boundary','semidiscrete','enthalpy-balance','positive-front'])
def generate():
    out=[];t=S.Symbol('t');o=Ops(S.Rational,S.exp,S.sqrt,S.sin,S.log)
    for m in specs():
        x=tuple(S.symbols(m['variables']));f=field(m['id'],t,x,o);m.update(dimension=len(x),equations=list(map(str,f)),aux=[],broad_domain=m['domain'])
        assert len(f)==len(x);out.append(m)
    return out

def graph_energy(y):
    r,s=y[:NG],y[NG:]
    return sum(x*x for x in r)/2+sum((r[i]+r[j])*(s[i]-s[j])**2/(4*den) for i,j,den in EDGES)
def phase_energy(y):
    p,u=y[:NC],y[NC:]
    return sum(x*x/2+z**4/4-z*z/2 for x,z in zip(u,p))+sum(x*x/2 for x in differences(p))
def pm_energy(y,log=None):
    return sum((1+d*d).log() if log is None else log(1+d*d) for d in differences(y))/2
def observable(key,y):
    if key=='perona-malik-periodic':return pm_energy(y)
    if key=='graph-wasserstein-hamiltonian':return graph_energy(y)
    if key=='caginalp-enthalpy':return phase_energy(y)
    if key=='stefan-conservative-fv':return y[NS]
    raise KeyError(key)
def invariants(key,y):
    if key=='perona-malik-periodic':return (sum(y),)
    if key=='graph-wasserstein-hamiltonian':return (sum(y[:NG]),graph_energy(y))
    if key=='caginalp-enthalpy':return (sum(y),)
    if key=='stefan-conservative-fv':return (sum(y[:NS])/NS+4*y[NS]-y[NS+1],)
    raise KeyError(key)
def checks():
    t=S.Symbol('t');o=Ops(S.Rational,S.exp,S.sqrt,S.sin,S.log)
    x=S.symbols(f'x:{NP}');f=field('perona-malik-periodic',t,x,o);E=pm_energy(x,S.log)
    assert S.simplify(sum(f))==0
    assert all(S.simplify(S.diff(E,v)+a)==0 for v,a in zip(x,f))
    assert S.simplify(sum(a*b for a,b in zip(x,f))+sum(d*d/(1+d*d) for d in differences(x)))==0
    x=S.symbols(f'x:{2*NG}');f=field('graph-wasserstein-hamiltonian',t,x,o);E=graph_energy(x)
    assert S.expand(sum(f[:NG]))==0 and all(S.expand(f[i]-S.diff(E,x[i+NG]))==S.expand(f[i+NG]+S.diff(E,x[i]))==0 for i in range(NG))
    assert S.expand(sum(S.diff(E,v)*a for v,a in zip(x,f)))==0
    x=S.symbols(f'x:{2*NC}');f=field('caginalp-enthalpy',t,x,o);E=phase_energy(x);u=x[NC:]
    assert S.expand(sum(f))==0
    assert S.expand(sum(S.diff(E,v)*a for v,a in zip(x,f))+sum(a*a for a in f[:NC])+sum(a*a for a in differences(u)))==0
    x=S.symbols(f'x:{NS+2}');f=field('stefan-conservative-fv',t,x,o)
    assert S.simplify(sum(f[:NS])/NS+4*f[NS]-f[NS+1])==0
    for m in specs():
        if m['id']=='graph-wasserstein-hamiltonian':
            for st in m['states']:assert sum(map(S.Rational,st[:NG]))==1
    return dict(peronaMass=True,peronaGradientEnergy=True,peronaQuadraticDissipation=True,graphMassHamiltonian=True,phaseEnthalpyEnergy=True,stefanHeatBalance=True,newMechanismFormulations=3,relatedDiscretizations=1)
