#!/usr/bin/env python3
"""Four source-traced benign analytic ODE mechanisms and calibration controls."""
from pathlib import Path
import json,math
import sympy as S
BASE=Path(__file__).resolve().parent

class Ops:
    def __init__(self,const,exp,sqrt,sin=None,log=None):self.R=const;self.exp=exp;self.sqrt=sqrt;self.sin=sin;self.log=log
    def sinh(self,x):return (self.exp(x)-self.exp(-x))/2


def field(key,t,y,o):
    R=o.R;E=o.exp
    if key=='flrw-exponential-scalar-fluid':
        phi,v,r,a=y;V=E(-phi/2);H=o.sqrt((r+v*v/2+V)/3)
        return (v,-3*H*v+V/2,-3*H*r,H*a)
    if key=='thermistor-capacitive-feedback':
        T,v=y;conductance=E(2-2/T)
        return (1-T+conductance*v*v,R(3,2)+t/4-v*(1+conductance))
    if key=='reversible-electrode-capacitance':
        eta,r,o1=y;j=(r*E(eta/2)-o1*E(-eta/2))/2
        return (R(1,2)+t/4-eta-j,(1-r)/4-j,(1-o1)/4+j)
    if key=='viscoplastic-resistance-hardening':
        sigma,s=y;rate=E(R(-1,1))*o.sinh(sigma/s)**2
        return (R(1,2)+t/8-rate,(1-s/2)*rate)
    # Exact analytic-flow controls; never count these as applications.
    if key=='control-exponential':return (E(-y[0]),)
    if key=='control-reciprocal':return (1/y[0],)
    if key=='control-sine':return (o.sin(y[0]),)
    if key=='control-square-root':return (o.sqrt(y[0]),)
    raise KeyError(key)

def qs(s):return [str(S.Rational(v))for v in s.split()]
def pos(*ids):return [dict(label=f'state {i} positive',const='0',terms=[[i,'1']])for i in ids]
def specs():
    yield dict(id='flrw-exponential-scalar-fluid',domain='astrophysics and cosmology',subtype='expanding constrained scalar-fluid dynamics',
      source=['https://doi.org/10.1103/PhysRevD.57.4686','https://arxiv.org/abs/gr-qc/9711068'],
      why='Flat Friedmann–Lemaître–Robertson–Walker scalar field plus pressureless matter. Eliminate the Friedmann constraint on its expanding square-root branch; state-dependent damping, exponential potential and density/scale expansion. Distinct from stellar hydrostatics or orbital dynamics.',
      mathematical="phi'=v, v'=-3Hv+V/2, rho'=-3H rho, a'=H a; V=exp(-phi/2), H=sqrt((rho+v²/2+V)/3). Normalized gravitational coupling and potential; no observational fit.",
      variables=['phi','v','rho','a'],states=[qs(s)for s in ['1/4 1/8 1/2 1','-1/2 1/2 1 1','1 -1/4 1/8 3/2']],
      regimes=['potential and matter balanced','larger matter and kinetic energy','low density and negative velocity'],h='1/16',guards=pos(2,3),tags=['autonomous','nested-exp-sqrt','constraint-eliminated','dissipative'])
    yield dict(id='thermistor-capacitive-feedback',domain='electrical and thermal engineering',subtype='temperature-dependent conductance with Joule heating',
      source=['https://www.dml.cz/manakin/handle/10338.dmlcz/134285','https://dml.cz/bitstream/handle/10338.dmlcz/134285/AplMat_40-1995-2_4.pdf'],
      why='Cimatti–Feireisl thermistor-capacitor circuit, their heat-balance and Kirchhoff ODEs. Use an illustrative positive conductance exp(2−2/T) and slowly varying supplied voltage; not a device design or optimization. Couples electrical and thermal state nonlinearly, unlike diode-only or independent thermal sensor models.',
      mathematical="T'=1−T+sigma(T)v², v'=3/2+t/4−(1+sigma(T))v, sigma(T)=exp(2−2/T); normalized positive heat capacity, thermal loss, series resistance and capacitance.",
      variables=['T','v'],states=[qs(s)for s in ['1 1/2','3/4 3/4','3/2 1/4']],regimes=['ambient temperature','cold thermistor with larger voltage','hot thermistor with smaller voltage'],
      h='1/32',guards=pos(0),tags=['nonautonomous','exp-reciprocal','electrothermal-feedback'])
    yield dict(id='reversible-electrode-capacitance',domain='electrochemistry',subtype='reversible charge transfer with surface concentrations',
      source=['https://www.frontiersin.org/journals/energy-research/articles/10.3389/fenrg.2020.582284/full','https://eprints.soton.ac.uk/156353/1/Journal_of_Engineering_Mathematics_2007_Richardson.pdf'],
      why='Illustrative normalized reversible charge-transfer interface: Randles-type double-layer charge balance, concentration-dependent Butler–Volmer current, and two finite reservoir-exchange equations. Generic redox species only; no named reaction chemistry, device optimization or application-specific parameters. Distinct from spatial ionic Poisson transport.',
      mathematical="j=(r exp(eta/2)−o exp(−eta/2))/2, eta'=1/2+t/4−eta−j, r'=(1−r)/4−j, o'=(1−o)/4+j. Capacitive current and reversible stoichiometric exchange; both surface concentrations evolve.",
      variables=['eta','r','o'],states=[qs(s)for s in ['1/8 3/4 5/4','-1/4 5/4 1/2','1/2 1/4 3/2']],regimes=['moderate concentration contrast','opposite potential and excess reduced species','low reduced-species concentration'],
      h='1/16',guards=pos(1,2),tags=['nonautonomous','affine-exponent-variable-coupling','reversible-transfer','positive-density'])
    yield dict(id='viscoplastic-resistance-hardening',domain='constitutive materials mechanics',subtype='smooth rate-dependent flow and hardening',
      source=['https://doi.org/10.1016/0749-6419(85)90004-X','https://ntrs.nasa.gov/archive/nasa/casi.ntrs.nasa.gov/19880012119.pdf'],
      why='Illustrative scalar, fixed-temperature smooth specialization of the internal-variable viscoplastic flow law: sinh activation stress divided by evolving deformation resistance, with constant saturation (zero rate exponent) and linear hardening branch. Not a fitted material or large-deformation constitutive solver.',
      mathematical="q=exp(−1)sinh(sigma/s)^2, sigma'=1/2+t/8−q, s'=(1−s/2)q. Normalized imposed strain rate and elastic modulus; positive stress and resistance below saturation two.",
      variables=['sigma','s'],states=[qs(s)for s in ['1/2 1','3/4 5/4','1/4 1/2']],regimes=['moderate stress and resistance','higher stress and hardened resistance','small deformation resistance'],
      h='1/32',guards=pos(0,1)+[dict(label='resistance below saturation',const='2',terms=[[1,'-1']])],
      tags=['nonautonomous','nested-sinh-rational','smooth-constitutive-branch'])

def controls():
    for key,y in [('control-exponential','1/3'),('control-reciprocal','5/4'),('control-sine','1/2'),('control-square-root','3/4')]:
        yield dict(id=key,dimension=1,states=[[y]],h='1/8',guards=pos(0),control=True)


def generate():
    out=[]
    for m in specs():
        x=S.symbols(m['variables']);t=S.Symbol('t');o=Ops(S.Rational,S.exp,S.sqrt,S.sin,S.log)
        f=field(m['id'],t,x,o);m.update(dimension=len(x),aux=[],equations=[str(v)for v in f],duplicate_group=m['id'],broad_domain=m['domain'])
        # All coordinate descriptions are source-traced actual analytic fields.
        assert len(f)==m['dimension']
        out.append(m)
    return out
if __name__=='__main__':
    M=generate();(BASE/'catalog.json').write_text(json.dumps(M,ensure_ascii=False,separators=(',',':'))+'\n')
    (BASE/'calibration-catalog.json').write_text(json.dumps(list(controls()),separators=(',',':'))+'\n')
    print([(m['id'],m['dimension'])for m in M])
