#!/usr/bin/env python3
"""Three source-traced benign mechanisms; one exact binary chart diagnostic."""
import sympy as S
from analytic_program import Ops
SCALE=2**14
def rober(y,R):
    u,v,w=y
    r1=R(1,25)*u;r2=R(30000000,1)*v*v;r3=R(10000,1)*v*w
    return -r1+r3,r1-r2-r3,r2
def to_physical(y,R):
    return y[0],y[1]/R(SCALE,1),y[2]
def to_scaled(y,R):
    return y[0],R(SCALE,1)*y[1],y[2]
def field(key,t,y,o):
    R=o.R
    if key=='robertson-stiff-scaled':
        # Exactly the physical evaluation DAG, surrounded by binary scaling.
        return to_scaled(rober(to_physical(y,R),R),R)
    if key=='robertson-stiff-physical':return rober(y,R)
    if key=='falkner-skan-ivp':
        x,u,v=y
        return u,v,-x*v-R(1,2)*(1-u*u)
    if key=='ricci-su2-diagonal':
        a,b,c=y
        return tuple(-4*(x*x-(z-w)*(z-w))/(z*w)for x,z,w in ((a,b,c),(b,c,a),(c,a,b)))
    raise KeyError(key)
def qs(s):return [str(S.Rational(x))for x in s.split()]
def positive(labels):return [dict(label=f'{z} positive',const='0',terms=[[i,'1']])for i,z in enumerate(labels)]
def specs():
    s=[qs(z)for z in ['1 1/64 1/1024','3/4 1/2 1/4','1/8 1 7/8']]
    source=['https://archimede.uniba.it/~testset/problems/rober.php','https://archimede.uniba.it/~testset/report/rober.pdf']
    shared=dict(domain='numerical analysis and abstract reaction-rate IVPs',subtype='stiff mass-conserving three-component quadratic transient',
        source=source,regimes=['small intermediate away from zero boundary','moderate scaled intermediate','rapid intermediate relaxation'],
        h='1/16384',tags=['autonomous','quadratic','stiff','fast-slow','positive','linear-invariant'],duplicate_group='robertson-stiff-scaled')
    yield dict(**shared,id='robertson-stiff-scaled',primary=True,variables=['u','s','w'],states=s,guards=positive(['u','s','w']),
      why='Standard mathematical ROBER IVP from the INdAM-Bari testset, equation II.10.1. Positive dyadic local states instead of the official (1,0,0) and short intervals before its long stiff regime. Scale the small middle coordinate by 2^14, using the same physical evaluation operations. Distinct fast exchange, quadratic sink and invariant mass. No experimental chemistry model or parameter optimization.',
      mathematical="For z=(u,v,w), r1=u/25,r2=30000000v²,r3=10000vw,z'=(-r1+r3,r1−r2−r3,r2). Stored coordinates (u,s,w)=(u,2^14v,w). Mass u+s/2^14+w constant.")
    yield dict(**shared,id='robertson-stiff-physical',primary=False,variables=['u','v','w'],states=[list(map(str,to_physical(tuple(map(S.Rational,z)),S.Rational)))for z in s],guards=positive(['u','v','w']),
      why='Exact diagonal affine chart of the same ROBER vector field. Evaluate the same arithmetic DAG, except without the power-of-two conversion. No independent equation count.',
      mathematical="Use z' above in (u,v,w) coordinates, mass u+v+w.")
    yield dict(id='falkner-skan-ivp',primary=True,domain='fluid mechanics and nonlinear boundary-value mathematics',subtype='third-order similarity equation with quadratic derivative coupling',
      source=['https://pmc.ncbi.nlm.nih.gov/articles/PMC4032703/','https://doi.org/10.1137/0129047'],
      why='Falkner–Skan equation in normalized similarity variable, source equation (7) in Analytic Approximate Solution for Falkner-Skan Equation and Yang–Chien 1975. Test finite regular local IVPs at fixed beta=1/2, not boundary-value solutions, wall shear estimates or parameter optimization. Distinct third-order nonlinear scalar similarity reduction.',
      mathematical="x'=u,u'=v,v'=−xv−(1−u²)/2, with independent variable the similarity coordinate.",
      variables=['x','u','v'],states=[qs(z)for z in ['0 0 3/4','1/2 1/2 1/4','-1/4 3/4 -1/8']],
      regimes=['near wall-like x,u zero','nonzero field and slope','negative value/slope branch'],
      h='1/16',guards=[],duplicate_group='falkner-skan-ivp',tags=['autonomous','quadratic','third-order','similarity-ivp'])
    yield dict(id='ricci-su2-diagonal',primary=True,domain='differential geometry and geometric PDE reduction',subtype='intrinsic homogeneous curvature-driven metric evolution',
      source=['https://arxiv.org/abs/1108.0526','https://arxiv.org/pdf/1108.0526'],
      why='Das–Prabhu–Kar equations (27)–(29) with alpha prime zero and Milnor structure constants all −2, giving unnormalized Ricci flow on SU(2) for a diagonal homogeneous metric. Positive definite metric branch, anisotropic and axisymmetric starts away from singularity. This is not coordinate motion of a curve or ambient graph; the metric itself changes.',
      mathematical="A'=4((B−C)²−A²)/(BC) and cyclic permutations. For A=B=C=r, all derivatives are −4, so round metrics evolve exactly as r(t)=r(0)−4t.",
      variables=['a','b','c'],states=[qs(z)for z in ['1 5/4 3/4','3/2 1 1/2','3/4 3/4 5/4']],
      regimes=['mild anisotropy','stronger anisotropy','axisymmetric slice'],
      h='1/128',guards=positive(['a','b','c']),duplicate_group='ricci-su2-diagonal',
      tags=['autonomous','rational','geometric-flow','positive-metric','homogeneous-reduction','finite-time-singularity'])
def generate():
    out=[];t=S.Symbol('t');o=Ops(S.Rational,S.exp,S.sqrt,S.sin,S.log)
    for m in specs():
        x=tuple(S.symbols(m['variables']));f=field(m['id'],t,x,o)
        m.update(dimension=len(x),equations=list(map(str,f)),aux=[],broad_domain=m['domain'])
        assert len(f)==len(x);out.append(m)
    return out
def checks():
    t=S.Symbol('t');o=Ops(S.Rational,S.exp,S.sqrt,S.sin,S.log);x=S.symbols('a:3')
    y=to_scaled(x,S.Rational);f=field('robertson-stiff-physical',t,x,o);g=field('robertson-stiff-scaled',t,y,o)
    assert S.expand(sum(f))==0
    assert all(S.expand(a-b)==0 for a,b in zip(g,to_scaled(f,S.Rational)))
    r=S.Symbol('r',positive=True);h=field('ricci-su2-diagonal',t,(r,r,r),o);assert h==(-4,-4,-4)
    h=field('ricci-su2-diagonal',t,x,o)
    # Exact pair-difference evolution in Das–Prabhu–Kar, eq (30) at alpha'=0.
    a,b,c=x;assert S.cancel(h[0]-h[1]+4*(a-b)*((a+b)**2-c*c)/(a*b*c))==0
    q=field('falkner-skan-ivp',t,(x[0],S.Integer(1),S.Integer(0)),o);assert q==(1,0,0)
    return dict(roberMass=True,binaryConjugacy=True,ricciRound=True,ricciDifference=True,falknerSkanLinearBranch=True,
        sourceFormulations=4,newMechanisms=3,nestedCoordinateControl=1)
