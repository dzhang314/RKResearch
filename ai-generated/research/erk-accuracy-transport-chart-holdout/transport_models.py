#!/usr/bin/env python3
"""Source-traced smooth transport, optimization and special-function mechanisms."""
import sympy as S
from analytic_program import Ops
N=4;L=5

def lap(v):
    n=len(v);return tuple(v[(i+1)%n]-2*v[i]+v[(i-1)%n]for i in range(n))
def d0(v):
    n=len(v);return tuple((v[(i+1)%n]-v[(i-1)%n])/2 for i in range(n))
def conservative(y,R):
    h,m=y[:N],y[N:];nu=R(1,8);flux=tuple(a*a/u+u*u/2 for u,a in zip(h,m))
    return tuple(-a+nu*b for a,b in zip(d0(m),lap(h)))+tuple(-a+nu*b for a,b in zip(d0(flux),lap(m)))
def physical(y,chart):
    if chart=='shallow-water-primitive':return tuple(y[:N])+tuple(a*b for a,b in zip(y[:N],y[N:]))
    assert chart=='shallow-water-conservative';return tuple(y)
def field(key,t,y,o):
    R=o.R
    if key=='shallow-water-conservative':return conservative(y,R)
    if key=='shallow-water-primitive':
        h,u=y[:N],y[N:];z=conservative(physical(y,key),R);dh,dm=z[:N],z[N:]
        return dh+tuple((a-b*d)/c for a,b,d,c in zip(dm,u,dh,h))
    if key=='entropic-transport-dual-flow':
        u,v=y[:2],y[2:];K=((R(1,4),R(1,8),R(1,16)),(R(1,16),R(1,4),R(1,8)))
        a=(R(3,8),R(5,8));b=(R(1,4),R(1,4),R(1,2))
        W=tuple(tuple(K[i][j]*o.exp(u[i]+v[j])for j in range(3))for i in range(2))
        return tuple(a[i]-sum(W[i])for i in range(2))+tuple(b[j]-sum(W[i][j]for i in range(2))for j in range(3))
    if key=='painleve-ii-log-determinant':
        q,v,r,ell=y;return v,t*q+2*q*q*q,-q*q,r
    if key=='cahn-hilliard-logarithmic':
        z=lap(y);mu=tuple(o.log(1+u)-o.log(1-u)-R(5,2)*u-R(1,8)*v for u,v in zip(y,z))
        return lap(mu)
    raise KeyError(key)

def qs(s):return [str(S.Rational(x))for x in s.split()]
def positive(ids):return [dict(label=f'depth {i} positive',const='0',terms=[[i,'1']])for i in ids]
def specs():
    u=[qs(s)for s in ['1 9/8 7/8 1 1/8 -1/8 0 1/4','3/4 5/4 1 3/2 1/2 -1/4 3/8 -1/8','3/8 1 7/8 5/4 -1/4 1/2 -3/8 1/8']]
    z=[list(map(str,physical(tuple(map(S.Rational,s)),'shallow-water-primitive')))for s in u]
    shared=dict(domain='free-surface hydrodynamics',source=['https://doi.org/10.1137/S1064827503431090','https://www.math.ntnu.no/conservation/2003/044.html'],
      subtype='two-component nonlinear conservative flux transport',regimes=['small depth and velocity contrasts','moderate uneven depth and opposing velocities','relatively shallow cell'],
      h='1/32',guards=positive(range(N)),duplicate_group='shallow-water-conservative',tags=['autonomous','rational-flux','periodic','conservative','semidiscrete'])
    yield dict(**shared,id='shallow-water-conservative',variables=[f'h{i}'for i in range(N)]+[f'm{i}'for i in range(N)],states=z,primary=True,
      why='Saint-Venant homogeneous flat-bottom flux U=(h,m), F=(m,m²/h+h²/2) in Audusse et al. (1.1). Independently chosen smooth periodic four-cell centered conservative flux with constant Laplacian viscosity 1/8; not their hydrostatic reconstruction, no shock or flood simulation. Distinct coupled height/momentum rational flux.',
      mathematical="h'=-D0 m+Δh/8, m'=-D0(m²/h+h²/2)+Δm/8, unit cell spacing; D0 central first difference and Δ periodic second difference.")
    yield dict(**shared,id='shallow-water-primitive',variables=[f'h{i}'for i in range(N)]+[f'u{i}'for i in range(N)],states=u,primary=False,
      why='Exact nonlinear coordinate transformation of the same finite ODE, m=h u. No independent structural or application count; compare physical height/momentum errors, not differences between spatial discretizations.',
      mathematical="Compute the same h',m' with m=h u. Let u'=(m'−u h')/h; map back to (h,m) exactly.")
    yield dict(id='entropic-transport-dual-flow',primary=True,domain='computational mathematics and optimization',subtype='entropy-regularized transport dual gradient flow',
      source=['https://papers.neurips.cc/paper_files/paper/2013/hash/af21d0c97db2e27e13572cbf59eb343d-Abstract.html','https://proceedings.mlr.press/v84/abid18a/abid18a.pdf#page=2'],
      why='Discrete entropy-regularized OT matrix-scaling equations (Abid and Gower eq 3). Take Euclidean negative gradient of the associated exponential dual potential; this constructed continuous ODE is not the alternating Sinkhorn iteration or its Wasserstein mirror-flow limit. Bipartite shared exponential interactions and additive-potential gauge invariance.',
      mathematical="T_ij=K_ij exp(u_i+v_j); u_i'=a_i−Σ_j T_ij,v_j'=b_j−Σ_i T_ij. K=((1/4,1/8,1/16),(1/16,1/4,1/8)), a=(3/8,5/8), b=(1/4,1/4,1/2). A positive synthetic kernel (cost −log K), no real data.",
      variables=['u0','u1','v0','v1','v2'],states=[qs(s)for s in ['0 0 0 0 0','1/4 -1/8 -1/4 1/2 0','-1/2 1/2 1/4 -1/8 1/8']],
      regimes=['zero potentials unequal marginal residuals','moderate asymmetric potentials','stronger contrast'],h='1/16',guards=[],duplicate_group='entropic-transport-dual-flow',
      tags=['autonomous','affine-exponential','bipartite','convex-gradient','linear-invariant'])
    states=[]
    for q,v,ell in [('3/8','-1/4','-1/8'),('1/2','1/8','0'),('-1/4','3/8','-1/4')]:
        q,v,ell=map(S.Rational,(q,v,ell));states.append(list(map(str,(q,v,v*v-q**4,ell))))
    yield dict(id='painleve-ii-log-determinant',primary=True,domain='computational statistics and special functions',subtype='Painlevé II with Fredholm-log derivative accumulation',
      source=['https://arxiv.org/abs/hep-th/9211141','https://www.math.ucdavis.edu/~tracy/selectedPapers/1990s/CV47.pdf'],
      why='Tracy–Widom Airy-kernel determinant formula, §I exact Painlevé II and log determinant derivatives. Test local regular rational IVP branches with r initially equal to v²−tq²−q⁴; arbitrary initial conditions are NOT the Hastings–McLeod boundary-value solution and do not compute the actual distribution. Auxiliary r,ell test integrated observables and nonlinear identity.',
      mathematical="q'=v,v'=tq+2q³,r'=−q²,ell'=r; exact identity r−v²+tq²+q⁴=0 initialized at t=0.",
      variables=['q','v','r','ell'],states=states,regimes=['positive decreasing q','positive increasing q','negative q moving toward zero'],
      h='1/16',guards=[],duplicate_group='painleve-ii-log-determinant',tags=['nonautonomous','cubic','augmented-observable','polynomial-invariant'])
    yield dict(id='cahn-hilliard-logarithmic',primary=True,domain='materials and phase-field computation',subtype='logarithmic constitutive barrier in conserved fourth-order diffusion',
      source=['https://doi.org/10.1016/j.jcpx.2019.100031','https://arxiv.org/abs/1712.03225'],
      why='Chen et al. logarithmic Flory–Huggins chemical potential, equation (4), constant mobility. Periodic five-cell semidiscretization. Nested material-law variant of the already tested Cahn–Hilliard mechanism, not an independent underlying PDE/new count. Tests logarithm branches and near-barrier derivatives.',
      mathematical="u'=Δ μ; μ=log(1+u)−log(1−u)−(5/2)u−Δu/8, unit periodic cells, |u_i|<1.",
      variables=[f'u{i}'for i in range(L)],states=[qs(s)for s in ['-1/4 0 1/4 1/8 -1/8','1/2 -3/8 1/8 -1/4 1/4','3/4 -5/8 1/2 -1/2 0']],
      regimes=['small amplitude','moderate separated values','closer to both barriers'],h='1/64',guards=[dict(label=f'{z:+d} barrier cell {i}',const='1',terms=[[i,str(z)]])for i in range(L)for z in (-1,1)],
      duplicate_group='cahn-hilliard-periodic',tags=['autonomous','logarithmic','fourth-order','mass-conserved','dissipative','semidiscrete'])

def generate():
    out=[];t=S.Symbol('t');o=Ops(S.Rational,S.exp,S.sqrt,S.sin,S.log)
    for m in specs():
        x=tuple(S.symbols(m['variables']));f=field(m['id'],t,x,o);m.update(dimension=len(x),equations=list(map(str,f)),aux=[],broad_domain=m['domain'])
        assert len(f)==len(x);out.append(m)
    return out

def model_checks():
    o=Ops(S.Rational,S.exp,S.sqrt,S.sin,S.log);t=S.Symbol('t');x=S.symbols('x:8');U=physical(x,'shallow-water-primitive')
    F=field('shallow-water-conservative',t,U,o);G=field('shallow-water-primitive',t,x,o)
    assert S.simplify(sum(F[:N]))==S.simplify(sum(F[N:]))==0
    assert all(S.simplify(F[i]-G[i])==0 for i in range(N))
    assert all(S.simplify(F[i+N]-x[i]*G[i+N]-x[i+N]*G[i])==0 for i in range(N))
    u=S.symbols('u:2');v=S.symbols('v:3');xx=u+v;W=field('entropic-transport-dual-flow',t,xx,o)
    assert S.simplify(sum(W[:2])-sum(W[2:]))==0
    q,v,r,ell=S.symbols('q v r ell');xx=(q,v,r,ell);I=r-v*v+t*q*q+q**4
    assert S.simplify(S.diff(I,t)+sum(S.diff(I,a)*b for a,b in zip(xx,field('painleve-ii-log-determinant',t,xx,o))))==0
    u=S.symbols('u:5');E=sum((1+x)*S.log(1+x)+(1-x)*S.log(1-x)-S.Rational(5,4)*x*x for x in u)+sum((u[(i+1)%L]-u[i])**2/16 for i in range(L))
    mu=tuple(S.diff(E,x)for x in u);F=field('cahn-hilliard-logarithmic',t,u,o)
    assert S.simplify(sum(F))==0 and all(S.simplify(a-b)==0 for a,b in zip(F,lap(mu)))
    # The energy identity follows from periodic discrete summation by parts.
    z=S.symbols('z:5');assert S.expand(sum(a*b for a,b in zip(z,lap(z)))+sum((z[(i+1)%L]-z[i])**2 for i in range(L)))==0
    return dict(shallowWaterConservativeMassMomentum=True,primitiveExactConjugacy=True,transportGaugeInvariant=True,
                painleveDifferentialIdentity=True,logCHMassAndEnergyIdentity=True,sourceFormulations=5,newMechanisms=3)
