"""New stratified exact-flow ODEs; all use dimensionless normalizations."""
import gmpy2 as gp
from fractions import Fraction as F
from functools import lru_cache
from math import prod
import mpmath as mp
C=gp.mpfr
def cast(x):
    return C(gp.mpq(x.numerator,x.denominator)) if isinstance(x,F) else C(x)
# rational linear networks; each row contains sparse (index, coefficient) pairs
def mat(rows):
    n=len(rows);return tuple(tuple(F(rows[i].get(j,0)) for j in range(n)) for i in range(n))
LINEAR={}
def lin(name,rows):LINEAR[name]=mat(rows)
lin('RLC series',[{1:1},{0:-4,1:-1}])
lin('closed-loop servo',[{1:1},{0:-2,1:-3,2:1},{2:-F(1,4)}])
lin('three-room heat network',[{0:-3,1:2},{0:2,1:-5,2:2},{1:2,2:-3}])
lin('non-normal transport cascade',[{0:-1,1:8},{1:-2,2:8},{2:-4,3:8},{3:-8}])
lin('elastic spring chain',[{3:1},{4:1},{5:1},{0:-2,1:1},{0:1,1:-2,2:1},{1:1,2:-2}])
lin('linearized integro-mode coupling',[{0:-1,1:2,2:-1},{0:-F(1,2),1:-2,3:2},{1:1,2:-3},{2:-1,3:-4}])
for n in (8,16):
    lin(f'periodic heat {n}',[{j:-2,(j-1)%n:1,(j+1)%n:1} for j in range(n)])
    lin(f'periodic upwind transport {n}',[{j:-2,(j-1)%n:2} for j in range(n)])
n=8
lin('semi-discrete wave', [{n+j:1} for j in range(n)]+[{j:-2,(j-1)%n:1,(j+1)%n:1} for j in range(n)])
def f(name,y):
    if name in LINEAR:
        A=LINEAR[name];return tuple(sum((cast(a)*v for a,v in zip(row,y) if a),C(0)) for row in A)
    x=y[0]
    if name=='radiative cooling':return (-x**4,)
    if name=='diode voltage':return (1-gp.exp(x),)
    if name=='quadratic drag':
        v=y[1];return (v,-v*v)
    if name=='reversible reaction':
        v=y[1];r=2*x-v;return (-r,r)
    if name=='bimolecular reaction':
        v,w=y[1:];r=x*v;return (-r,-r,r)
    if name=='replicator competition':
        v=y[1];r=x*v;return (r,-r)
    if name=='radial damped rotor':
        v=y[1];r2=x*x+v*v;return (-r2*x-v,x-r2*v)
    if name=='time-forced heat':
        v=y[1];return (C(1),-2*v+gp.sin(x))
    if name=='gravitational vertical drag':
        v=y[1];return (v,1-v*v)
    raise KeyError(name)
def exact_nonlin(name,start,t):
    x=tuple(cast(v) for v in start);t=cast(t);a=x[0]
    if name=='radiative cooling':return (a/(1+3*t*a**3)**(C(1)/3),)
    if name=='diode voltage':return (-gp.log(1+(gp.exp(-a)-1)*gp.exp(-t)),)
    if name=='quadratic drag':
        v=x[1];return (a+gp.log(1+t*v),v/(1+t*v))
    if name=='reversible reaction':
        total=sum(x);v=total/3+(a-total/3)*gp.exp(-3*t);return (v,total-v)
    if name=='bimolecular reaction':
        assert a==x[1];v=a/(1+a*t);return (v,v,x[2]+a-v)
    if name=='replicator competition':
        tot=sum(x);v=tot/(1+(tot/a-1)*gp.exp(-tot*t));return(v,tot-v)
    if name=='radial damped rotor':
        v=x[1];scale=1/gp.sqrt(1+2*t*(a*a+v*v));return (scale*(a*gp.cos(t)-v*gp.sin(t)),scale*(v*gp.cos(t)+a*gp.sin(t)))
    if name=='time-forced heat':
        particular=lambda z:(2*gp.sin(z)-gp.cos(z))/5
        return (a+t,particular(a+t)+(x[1]-particular(a))*gp.exp(-2*t))
    if name=='gravitational vertical drag':
        v=x[1];w=gp.atanh(v);z=w+t;return (a+gp.log(gp.cosh(z)/gp.cosh(w)),gp.tanh(z))
    raise KeyError(name)
# Group by application, not just number of examples. Two initial states per case.
specs=[]
def add(n,domain,centers,h=F(1,16),horizon=F(1)):
    starts=[tuple(F(v) for v in centers),tuple(F(v)+F((i%3)-1,16) for i,v in enumerate(centers))]
    if n=='bimolecular reaction':starts[1]=(F(5,8),F(5,8),F(1,4))
    specs.append((n,domain,h,horizon,starts))
add('RLC series','circuits and control',[1,F(1,2)])
add('closed-loop servo','circuits and control',[1,F(1,2),F(1,4)])
add('diode voltage','circuits and control',[F(1,2)])
add('three-room heat network','thermal',[1,F(1,4),F(1,2)])
add('time-forced heat','thermal',[0,F(1,2)])
add('radiative cooling','thermal',[F(3,4)])
add('quadratic drag','mechanics',[F(1,4),F(3,4)])
add('elastic spring chain','mechanics',[1,0,F(1,4),0,F(1,2),0])
add('gravitational vertical drag','mechanics',[0,F(1,2)])
add('radial damped rotor','oscillations',[F(3,4),F(1,2)])
add('reversible reaction','chemical kinetics',[F(1,2),F(1,4)])
add('bimolecular reaction','chemical kinetics',[F(1,2),F(1,2),F(1,8)])
add('replicator competition','population dynamics',[F(1,4),F(3,4)])
add('non-normal transport cascade','linear dynamics',[F(1,4),F(1,2),F(1,4),F(1,8)])
add('linearized integro-mode coupling','linear dynamics',[F(1,4),F(1,2),F(1,4),F(1,8)])
for n in (8,16):
    add(f'periodic heat {n}','PDE diffusion',[F((i*i)%7,8)+F(1,4) for i in range(n)])
    add(f'periodic upwind transport {n}','PDE transport',[F((i*i)%7,8)+F(1,4) for i in range(n)])
add('semi-discrete wave','PDE waves',[F((i*i)%7,8) for i in range(8)]+[F(i%3,8) for i in range(8)])
@lru_cache(None)
def transition(name,t,decimal_digits=70):
    # high precision independently evaluated matrix exponential.
    with mp.workdps(decimal_digits):
        a=mp.matrix([[mp.mpf(x.numerator)/x.denominator for x in row] for row in LINEAR[name]])
        e=mp.expm(mp.mpf(t.numerator)/t.denominator*a)
        return tuple(tuple(mp.nstr(e[i,j],decimal_digits-3) for j in range(e.cols)) for i in range(e.rows))
def exact(name,start,t):
    if name not in LINEAR:return exact_nonlin(name,start,t)
    E=transition(name,t);y=tuple(cast(v) for v in start)
    return tuple(sum((C(a)*v for a,v in zip(row,y)),C(0)) for row in E)
