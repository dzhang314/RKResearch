#!/usr/bin/env python3
"""Frozen benign hybrid IVPs, independent analytic branch flows and event enclosures."""
from dataclasses import dataclass
from pathlib import Path
import json,math,hashlib
import gmpy2 as G
Q=G.mpq
F=G.mpfr
BASE=Path(__file__).resolve().parent

@dataclass
class Model:
    id:str;domain:str;initial:tuple;mode:int;H:object;T:object;source:list;description:str
    def manifest(self):
        return dict(id=self.id,domain=self.domain,initial=list(map(str,self.initial)),initialMode=self.mode,
             H=str(self.H),T=str(self.T),source=self.source,description=self.description)

def models():
    return [
      Model('bouncing-ball','inelastic mechanical reset',(Q(1),Q(1,4)),0,Q(1,2),Q(7),
        ['https://escholarship.org/uc/item/9pb477q2','https://www.sciencedirect.com/science/article/pii/S1751570X15000606'],
        'height\'=velocity, velocity\'=-1. Downward height=0 event, project height=0 and reverse velocity with restitution 3/4. Horizon before Zeno.'),
      Model('driven-hysteretic-thermostat','time-dependent relay hysteresis',(Q(5,4),),0,Q(1,4),Q(6),
        ['https://cdn.aaai.org/Symposia/Spring/1999/SS-99-05/SS99-05-017.pdf','https://beckassets.blob.core.windows.net/product/readingsample/769345/9780521765053_excerpt_001.pdf'],
        'Heating (mode 0): temperature\'=3+t/16-temperature, switch at 2. Cooling (mode 1): temperature\'=3(0+t/16-temperature)/4, switch at 1. Continuous state at each switch. The slow time ramp is the frozen nonautonomous extension of the two-mode thermostat.'),
      Model('spring-block-stick-slip','static constraint and slip',(Q(1,4),Q(0)),0,Q(1,2),Q(14),
        ['https://arxiv.org/abs/chao-dyn/9707004','https://www.sciencedirect.com/science/article/pii/S0022460X15004265'],
        'Relative position x=block position minus pulling-support position; speed V=1. Static threshold Fs=3/2, positive kinetic friction Fk=1/2. Stick (mode 0): x\'=-1,v\'=0; release at x=-3/2,v=0. Positive slip (mode 1): x\'=v-1,v\'=-x-1/2; stop on downward v=0. All exact reattachments satisfy the static threshold.'),
      Model('conical-tank-refill','nonlinear drainage with threshold reset',(Q(9,16),),0,Q(1,32),Q(5),
        ['https://www.math.uwaterloo.ca/~sdalessi/EJP-2021Torricelli.pdf','https://doi.org/10.3390/hydrology7020023'],
        'Positive height in an ideal conical tank, area proportional to height^2, Torricelli outflow. height\'=-1/(8 height sqrt(height)). At height=1/4 ideal instantaneous refill to height=1. Smooth continuation never approaches empty-tank singularity in the frozen trial-step regime.')]
def rhs(s,m,t,y):
    if s.id=='bouncing-ball':return (y[1],F(-1))
    if s.id=='driven-hysteretic-thermostat':
        a=F(1)if m==0 else F(3)/4;z=F(3)if m==0 else F(0)
        return (a*(z+t/16-y[0]),)
    if s.id=='spring-block-stick-slip':return (F(-1),F(0))if m==0 else(y[1]-1,-y[0]-F(1)/2)
    if s.id=='conical-tank-refill':
        if y[0]<=0:raise ArithmeticError('drainage continuation left positive branch')
        return (-1/(8*y[0]*G.sqrt(y[0])),)
    raise KeyError(s.id)
def guard(s,m,t,y):
    if s.id=='bouncing-ball':return y[0]
    if s.id=='driven-hysteretic-thermostat':return 2-y[0] if m==0 else y[0]-1
    if s.id=='spring-block-stick-slip':return y[0]+F(3)/2 if m==0 else y[1]
    if s.id=='conical-tank-refill':return y[0]-F(1)/4
    raise KeyError(s.id)
def grad(s,m):
    if s.id=='bouncing-ball':return (Q(1),Q(0))
    if s.id=='driven-hysteretic-thermostat':return (Q(-1)if m==0 else Q(1),)
    if s.id=='spring-block-stick-slip':return (Q(1),Q(0))if m==0 else(Q(0),Q(1))
    if s.id=='conical-tank-refill':return (Q(1),)
def reset(s,m,t,y):
    if s.id=='bouncing-ball':return (F(0),-3*y[1]/4),m
    if s.id=='driven-hysteretic-thermostat':return (F(2 if m==0 else 1),),1-m
    if s.id=='spring-block-stick-slip':
        if m==0:return (F(-3)/2,F(0)),1
        if abs(y[0])>F(3)/2:raise ArithmeticError('static reattachment inadmissible')
        return (y[0],F(0)),0
    if s.id=='conical-tank-refill':return (F(1),),m
    raise KeyError(s.id)

def flow(s,m,t,y,h):
    """Exact analytic smooth-branch formula, including negative-time extension for saltation."""
    t=F(t);h=F(h);y=tuple(F(x)for x in y)
    if s.id=='bouncing-ball':return(y[0]+h*y[1]-h*h/2,y[1]-h)
    if s.id=='driven-hysteretic-thermostat':
        a=F(1)if m==0 else F(3)/4;z=F(3)if m==0 else F(0);beta=F(1)/16
        return (z+beta*(t+h)-beta/a+(y[0]-z-beta*t+beta/a)*G.exp(-a*h),)
    if s.id=='spring-block-stick-slip':
        if m==0:return(y[0]-h,y[1])
        a,b=G.cos(h),G.sin(h);q,v=y[0]+F(1)/2,y[1]-1
        return(q*a+v*b-F(1)/2,-q*b+v*a+1)
    if s.id=='conical-tank-refill':
        z=y[0]*y[0]*G.sqrt(y[0])-5*h/16
        if z<=0:raise ArithmeticError('analytic branch reaches singularity')
        return (G.rootn(z*z,5),)
    raise KeyError(s.id)

# Exact Q intervals. Every transcendental operation is outward rounded at 384 bits.
P=384
def trans(op,a,n=None):
    a=Q(a)
    vals=[]
    for mode in (G.RoundDown,G.RoundUp):
        with G.context(precision=P,round=mode):
            x=F(a)
            y=op(x)if n is None else op(x,n)
            vals.append(Q(y))
    return tuple(vals)
def sqrt_interval(a):return trans(G.sqrt,a)
def exp_interval(a):return trans(G.exp,a)
def root_interval(a,n):return trans(G.rootn,a,n)
def pi_interval():
    ans=[]
    for mode in (G.RoundDown,G.RoundUp):
        with G.context(precision=P,round=mode):ans.append(Q(G.const_pi()))
    return tuple(ans)
def plus(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[1],-a[0]
def minus(a,b):return plus(a,neg(b))
def mul(a,b):
    z=[x*y for x in a for y in b];return min(z),max(z)
def sc(a,c):return mul(a,(Q(c),Q(c)))
def mid(a):return(a[0]+a[1])/2
def width(a):return a[1]-a[0]
def const(a):return Q(a),Q(a)
def trig_interval(a,which):
    # cos and sin are 1-Lipschitz. Evaluate the midpoint outward instead of
    # assuming monotonicity over an unknown interval. Include argument conversion.
    c=mid(a);vals=[]
    for mode in (G.RoundDown,G.RoundUp):
        with G.context(precision=P,round=mode):
            x=F(c);y=which(x);vals.append((Q(y),abs(Q(x)-c)))
    rad=width(a)/2+max(z[1]for z in vals)
    return vals[0][0]-rad,vals[1][0]+rad
def heat_value(m,t0,y0,t):
    a=Q(1)if m==0 else Q(3,4);z=Q(3)if m==0 else Q(0);b=Q(1,16)
    c=y0-z-b*t0+b/a
    return plus(const(z+b*t-b/a),sc(exp_interval(-a*(t-t0)),c))
def heat_guard(m,t0,y0,t):
    v=heat_value(m,t0,y0,t)
    return minus(const(2),v)if m==0 else minus(v,const(1))
def heat_root(m,t0,y0):
    # Exact rational sign brackets for the analytic scalar branch.
    # With t in [0,9], hot target>upper threshold and cold target<lower.
    lo=t0;hi=t0+Q(2)
    assert heat_guard(m,t0,y0,lo)[0]>0
    assert heat_guard(m,t0,y0,hi)[1]<0,(m,float(t0),float(hi))
    tol=Q(1,2**245)
    while hi-lo>tol:
        c=(lo+hi)/2;g=heat_guard(m,t0,y0,c)
        if g[0]>0:lo=c
        elif g[1]<0:hi=c
        else:
            # An exact root might lie extremely close to a dyadic midpoint.
            a=c-tol/4;b=c+tol/4
            assert heat_guard(m,t0,y0,a)[0]>0 and heat_guard(m,t0,y0,b)[1]<0
            lo,hi=a,b;break
    return lo,hi

def exact_events(s):
    """Exact-form event schedule, intervals and exact branch endpoint enclosure."""
    T=Q(s.T);E=[]
    def add(a,m,ym,yp,mp,kind):
        E.append(dict(time=a,mode=m,afterMode=mp,minus=ym,plus=yp,kind=kind))
    if s.id=='bouncing-ball':
        y0,v0=s.initial;V=sqrt_interval(v0*v0+2*y0);a=plus(const(v0),V);k=0
        while a[1]<T:
            pre=[const(0),neg(sc(V,Q(3,4)**k))];post=[const(0),sc(V,Q(3,4)**(k+1))]
            add(a,0,pre,post,0,'impact');k+=1
            a=plus(a,sc(post[1],2))
        assert a[0]>T
        last=E[-1];dt=minus(const(T),last['time']);vp=last['plus'][1]
        final=[minus(mul(vp,dt),sc(mul(dt,dt),Q(1,2))),minus(vp,dt)];mode=0
    elif s.id=='driven-hysteretic-thermostat':
        a=const(0);m=0;y0=s.initial[0]
        # Absolute event times increase with the previous event time: for
        # fixed t the heat/cool guard increases with starting time t0.
        while True:
            r0=heat_root(m,a[0],y0);r1=heat_root(m,a[1],y0);b=(r0[0],r1[1])
            if b[0]>T:break
            assert b[1]<T,(float(b[0]),float(b[1]),float(T))
            v=const(2 if m==0 else 1);add(b,m,[v],[v],1-m,'heat-stop'if m==0 else 'heat-start')
            a=b;y0=v[0];m=1-m
        vals=[heat_value(m,z,y0,T)for z in a];final=[(min(v[0]for v in vals),max(v[1]for v in vals))];mode=m
    elif s.id=='spring-block-stick-slip':
        a=const(s.initial[0]+Q(3,2));b=sc(pi_interval(),Q(3,2));m=0
        while a[1]<T:
            if m==0:pre=[const(Q(-3,2)),const(0)];post=pre;kind='release'
            else:pre=[const(Q(1,2)),const(0)];post=pre;kind='reattach'
            add(a,m,pre,post,1-m,kind)
            a=plus(a,b if m==0 else const(2));m=1-m
        assert a[0]>T
        last=E[-1];mode=last['afterMode'];dt=minus(const(T),last['time'])
        if mode==0:final=[minus(last['plus'][0],dt),const(0)]
        else:
            c=trig_interval(dt,G.cos);z=trig_interval(dt,G.sin)
            # x+1/2=-cos(dt)-sin(dt); v-1=sin(dt)-cos(dt).
            final=[minus(neg(plus(c,z)),const(Q(1,2))),plus(const(1),minus(z,c))]
    elif s.id=='conical-tank-refill':
        a=Q(211,320);mode=0
        while a<T:
            add(const(a),0,[const(Q(1,4))],[const(1)],0,'refill');a+=Q(31,10)
        assert a>T
        dt=T-E[-1]['time'][0];v=1-Q(5,16)*dt;final=[root_interval(v*v,5)]
    else:raise KeyError(s.id)
    return dict(id=s.id,events=E,final=final,finalMode=mode)

def encode_ref(r):
    E=[]
    for z in r['events']:
        E.append(dict(time=list(map(str,z['time'])),mode=z['mode'],afterMode=z['afterMode'],
         minus=[list(map(str,v))for v in z['minus']],plus=[list(map(str,v))for v in z['plus']],kind=z['kind']))
    return dict(id=r['id'],events=E,final=[list(map(str,v))for v in r['final']],finalMode=r['finalMode'])
def event_centres(s,bits=320):
    # Analytic interval midpoints, not any RK calculations.
    r=exact_events(s)
    with G.context(precision=bits):
        e=[dict(time=F(mid(z['time'])),mode=z['mode'],afterMode=z['afterMode'],
             minus=tuple(F(mid(a))for a in z['minus']),plus=tuple(F(mid(a))for a in z['plus']),
             kind=z['kind'])for z in r['events']]
        final=tuple(F(mid(a))for a in r['final'])
    return e,final,r['finalMode']

if __name__=='__main__':
    design=dict(models=[s.manifest()for s in models()],precisions={'trajectory':192,'analyticReference':384},
       trajectoryAlgorithms=['grid-delay','linear','hermite','re-step','event-oracle'],globalLevels=[0,1,2,3],
       localLevels=[0,1,2,3],localTransitions='first occurrence of every kind, exact left state at event minus phase times step',localPhases=['1/8','1/4','3/8','1/2','5/8','3/4','7/8'],
       eventTolerance='2^-150 on scalar guard or fraction; safeguarded secant and bisection',
       scoreFloor='2^-125',globalMethods='18 published p5-p8 + Heun2, classical RK4, 3/8 (local additionally eight extrapolation controls)',
       gridDefinition='macro grid starts at zero, event splits retain remainder; same guard projection/reset across policies; no adaptive acceptance')
    (BASE/'design.json').write_text(json.dumps(design,sort_keys=True,indent=1)+'\n')
    E={s.id:encode_ref(exact_events(s))for s in models()}
    (BASE/'analytic-reference.json').write_text(json.dumps(E,sort_keys=True,indent=1)+'\n')
    for s in models():
        e=exact_events(s);ww=[width(r['time'])for r in e['events']]+[width(r)for r in e['final']]
        print(s.id,'event times',[(r['kind'],float(mid(r['time'])))for r in e['events']],
              'T-state',[float(mid(r))for r in e['final']], 'max interval width',float(max(ww)))
    print('design SHA256',hashlib.sha256((BASE/'design.json').read_bytes()).hexdigest())
