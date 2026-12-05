#!/usr/bin/env python3
"""Source-anchored, illustrative new nonlinear IVP formulations: no mesh/IC variants."""
from pathlib import Path
from fractions import Fraction as F
import json
S=[]
def add(id,domain,subtype,source,why,variables,aux,equations,x0,h,tags=(),guard=(),sourceNote=''):
    v=variables.split() if isinstance(variables,str) else variables
    assert len(v)==len(equations)==len(x0) and len(set(v))==len(v)
    S.append(dict(id=id,domain=domain,broad_domain=domain,subtype=subtype,source=source,
        sourceNote=sourceNote or 'Analyst-selected dimensionless parameters, initial state and short smooth IVP; not a reproduction of physical calibration.',
        why=why,variables=v,aux=aux,equations=equations,x0=list(map(str,x0)),h=h,tags=list(tags),guard=list(guard),duplicate_group=id))

add('overdetermined-gauss-newton-flow','computational-math','least-squares-normal-equations',
    'https://doi.org/10.1007/s10013-020-00441-z',
    'Rectangular nonlinear residual and state-dependent normal metric; differs from square continuous Newton root finding and plain gradient flow.',
    'x y',[('r1','x*x+y-1'),('r2','x+y*y-1/2'),('r3','x+2*y-1/4'),
           ('g11','4*x*x+2'),('g12','2*x+2*y+2'),('g22','4*y*y+5'),
           ('v1','2*x*r1+r2+r3'),('v2','r1+2*y*r2+2*r3'),('det','g11*g22-g12*g12')],
    ['(g12*v2-g22*v1)/det','(g12*v1-g11*v2)/det'],['2/3','1/4'],'1/32',('rational','optimization'),
    sourceNote='The source defines the Gauss–Newton ODE. Here three illustrative residuals in two variables give a genuinely rectangular local least-squares instance; no global convergence assertion.')

add('primal-dual-constraint-flow','computational-math','saddle-dynamics',
    'https://www.sciencedirect.com/science/article/pii/S1751570X25001001',
    'Coupled descent/ascent in a primal nonlinear constraint and its multiplier; not unconstrained gradient, root finding, or projection onto a fixed manifold.',
    'x y lam',[],['1-x-x**3-lam*y','1-y-lam*x','x*y-1/2'],
    ['3/4','2/3','1/5'],'1/32',('cubic','optimization','saddle'),
    sourceNote='The source discusses Arrow–Hurwicz descent/ascent dynamics. Our illustrative nonlinear equality is not covered by any convex convergence claim.')

add('graph-log-mean-transport','computational-math','discrete-transport-metric',
    'https://arxiv.org/abs/1102.5238',
    'State-dependent pair mobility in the logarithmic-mean transport geometry; quadratic potential does not reduce to the earlier linear Markov or local Fisher–Rao gradient flows.',
    'p0 p1 p2',[('m01','(p0-p1)/(log(p0)-log(p1))'),('m12','(p1-p2)/(log(p1)-log(p2))'),
                 ('j01','m01*(p1+1/4-p0)'),('j12','m12*(p2-1/8-p1-1/4)')],
    ['j01','j12-j01','-j12'],['1/2','1','3/2'],'1/64',('logarithmic','mass-conservation'),('positive','ordered-separated'),
    sourceNote='Logarithmic mean from the finite-state transport metric; use the quadratic energy plus a fixed linear potential rather than entropy, so the field remains nonlinear.')

q=[[f'q{i}{j}'for j in range(3)]for i in range(3)]
a=[['-1','t+1/2','1/4'],['-1/3','-1/2','sin(t)'],['t/3','1/5','-3/4']]
aux=[(f'a{i}{j}',a[i][j])for i in range(3)for j in range(3)]
aux.extend((f'z{i}{j}','+'.join(f'a{i}{k}*q{k}{j}'for k in range(3)))for i in range(3)for j in range(3))
aux.extend((f'b{i}{j}','+'.join(f'q{k}{i}*z{k}{j}' for k in range(3)))for i in range(3)for j in range(3))
aux.extend((f's{i}{j}',f'b{i}{j}' if i>j else f'-b{j}{i}')for i in range(3)for j in range(3)if i!=j)
rhs=['+'.join(f'q{i}{k}*s{k}{j}'for k in range(3)if k!=j)for i in range(3)for j in range(3)]+[f'b{i}{i}'for i in range(3)]
c=F(3,5);s=F(4,5)
q0=[c,-s*c,s*s,s,c*c,-c*s,0,s,c]
add('continuous-qr-log-growth','computational-math','matrix-factorization-on-frame',
    'https://doi.org/10.1137/S0036142993247311',
    'Nonlinear orthogonal-frame evolution with accumulated triangular growth rates; unlike evolving the original linear system, eigenvector gradient, or matrix square-root flow.',
    [z for row in q for z in row]+['l0','l1','l2'],aux,rhs,q0+[0,0,0],'1/32',('time-dependent','manifold','matrix'),('orthogonal-initial',),
    sourceNote='Continuous-QR equations on O(3), Q\'=Q S with S skew from the strict lower part of B=Q^T A(t) Q; log diagonal growth has derivative diag(B). A(t) is illustrative noncommuting forcing.')

add('bouc-wen-positive-loading','mechanics-materials','hysteretic-memory',
    'https://doi.org/10.1061/JMCEA3.0002106',
    'Phenomenological restoring-force memory with rate-dependent saturation of internal displacement; unlike prior friction bristle or polarization relaxation.',
    'x v z',[],['v','1+sin(t)/4-v/5-2*x/5-3*z/5','v*(1-3*z**3/2)'],
    ['1/4','3/5','3/10'],'1/32',('time-dependent','quartic','hysteresis'),('positive-loading',),
    sourceNote='Bouc–Wen positive velocity and positive internal state branch with exponent 3. Every reference and stage stays in this smooth branch; not a nonsmooth event test.')

add('giesekus-tensor-shear','mechanics-materials','tensor-constitutive-relaxation',
    'https://doi.org/10.1016/0377-0257(82)85016-7',
    'Quadratic tensor mobility and relaxation; same broad viscoelastic application as FENE-P but a distinct constitutive equation, not a parameter variant.',
    'a b c',[],['2*c-(a-1)-((a-1)**2+c*c)/4','-(b-1)-((b-1)**2+c*c)/4','b-c-c*(a+b-2)/4'],
    ['5/4','1','1/4'],'1/64',('quadratic-tensor','rheology'),('positive-definite',))

add('homogeneous-k-epsilon','continuum','two-scale-closure',
    'https://doi.org/10.1016/0045-7825(74)90029-2',
    'Homogeneous positive two-scale closure balancing production and dissipation; not a single relaxation constant or discretized velocity equation.',
    'k e',[('prod','9*k*k/(25*e)')],['prod-e','(36*e*prod)/(25*k)-(48*e*e)/(25*k)'],
    ['3/2','1/2'],'1/64',('rational','positive'),('positive',),
    sourceNote='Standard k–epsilon closure with uniform prescribed shear and no spatial transport; nondimensional local equations, no physical design target.')

N=3;v=[f'd{i}'for i in range(N)]+[f'm{i}'for i in range(N)]
aux=[(f'f{i}',f'm{i}*m{i}/d{i}+d{i}*d{i}/2')for i in range(N)]
rhs=[]
# Constant-speed smooth numerical dissipation, one fixed mesh.
for label,flux in (('d','m'),('m','f')):
    for i in range(N):
        j=(i+1)%N;k=(i-1)%N
        rhs.append(f'({flux}{k}-{flux}{j})/2+({label}{j}-2*{label}{i}+{label}{k})')
add('shallow-water-periodic-pressure','continuum','coupled-pressure-conservation',
    'https://publications.imp.fu-berlin.de/478/',
    'Nonlinear depth/momentum pressure flux coupling in a conservative semidiscrete system; unlike scalar Burgers, passive transport, or hillslope reservoir equations.',
    v,aux,rhs,['1','5/4','3/4','1/5','1/4','1/10'],'1/128',('rational','conservation','semidiscrete'),('water-depth',),
    sourceNote='Flat-bottom Saint-Venant flux F=(m,m²/d+d²/2); illustrative centered flux plus fixed constant numerical dissipation. One three-cell periodic mesh, smooth positive-depth evolution, no shock crossing.')

add('flrw-exponential-scalar-field','cosmology','self-consistent-cosmological-expansion',
    'https://doi.org/10.1103/PhysRevD.57.4686',
    'Scalar kinetic/potential and fluid density determine an expanding rate via the Friedmann constraint; unlike equilibrium TOV radius ODE.',
    'phi v rho',[('pot','exp(-2*phi)'),('hub','sqrt((rho+v*v/2+pot)/3)')],
    ['v','-3*hub*v+2*pot','-3*hub*rho'],['1/4','1/5','3/4'],'1/64',('exp','sqrt','constraint'),('positive-density',),
    sourceNote='Spatially flat expanding FLRW model with exponential scalar potential and dust, in cosmic time and normalized 8πG=1 units. Illustrative local experiment.')

aux=[(f'j{i}',f'(1+((T{i}+T{(i+1)%N})/2)**2)*(T{(i+1)%N}-T{i})')for i in range(N)]
rhs=[f'q{(i-1)%N}-q{i}'for i in range(N)]+[f'-2*(q{i}+j{i})'for i in range(N)]
add('cattaneo-thermal-flux-memory','continuum','hyperbolic-flux-relaxation',
    'https://www.sciencedirect.com/science/article/pii/S0735193307001637',
    'Dynamic heat flux is a separate relaxation variable, giving temperature/flux storage; differs structurally from Fourier diffusion and the earlier log-state treatment of heat.',
    [f'T{i}'for i in range(N)]+[f'q{i}'for i in range(N)],aux,rhs,
    ['1','5/4','3/4','1/8','-1/8','1/16'],'1/128',('cubic','semidiscrete','flux-memory'),('temperature-positive',),
    sourceNote='Maxwell–Cattaneo heat-flux equation and energy conservation, with illustrative nonlinear conductivity 1+T² and one periodic staggered mesh; original Cattaneo (1958), CRAS 247, 431–433, record https://cir.nii.ac.jp/crid/1572261550139130624. The cited analytical study treats constant conductivity; ours is a nonlinear constitutive variant.')

cs=['1/8','1/10','1/12'];ds=['1/16','1/18','1/20']
add('isoelastic-cournot-adjustment','economics','reciprocal-aggregate-marginal-feedback',
    'https://www.sciencedirect.com/science/article/abs/pii/S0096300313000192',
    'Reciprocal aggregate demand and heterogeneous marginal-cost adjustment; not linear-demand LV, Kaldor investment, or Ramsey growth.',
    'q0 q1 q2',[('price','1/(q0+q1+q2)')],[f'q{i}*(price-q{i}*price*price-{cs[i]}-{ds[i]}*q{i})'for i in range(3)],
    ['3/4','1','5/4'],'1/16',('rational','aggregate-feedback'),('positive',),
    sourceNote='Isoelastic Cournot demand p=1/sum(q) as in continuous-time adjustment literature; illustrative multiplicative gradient adjustment and quadratic costs, used only as a mathematical IVP.')

n=4
aux=[(f'a{i}{j}',f'1/(1+(x{j}-x{i})**2)')for i in range(n)for j in range(i+1,n)]
def a(i,j):return f'a{min(i,j)}{max(i,j)}'
rhs=['('+'+'.join(f'{a(i,j)}*(x{j}-x{i})'for j in range(n)if i!=j)+')/(1+'+'+'.join(a(i,j)for j in range(n)if i!=j)+')'for i in range(n)]
add('normalized-nonlinear-alignment','network-dynamics','row-normalized-state-dependent-interactions',
    'https://doi.org/10.1137/120901866',
    'State-dependent asymmetric row normalization of symmetric pair interactions; unlike fixed-weight Markov exchange or phase-sine Kuramoto coupling.',
    [f'x{i}'for i in range(n)],aux,rhs,['-1','-1/4','3/4','2'],'1/32',('rational','translation-invariant'),
    sourceNote='Motsch–Tadmor normalized continuous consensus model, with smooth positive illustrative influence 1/(1+r²); generic mathematical network, no real-person interactions.')

if __name__=='__main__':
    assert len(S)==len({z['duplicate_group']for z in S})==12
    Path(__file__).with_name('catalog.json').write_text(json.dumps(S,indent=2)+'\n')
