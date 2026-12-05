import study as st
from study import *
from collections import defaultdict
# New distinct order-three family, exact rational quadrature at three nodes.
for a,b in [(F(1,2),F(1)),(F(1,3),F(2,3)),(F(1),F(1,2)),(F(1,2),F(3,4)),(F(2,3),F(1)),(F(1,4),F(3,4)),(F(1,10),F(1)),(F(2),F(1)),(F(-1),F(1)),(F(1,5),F(2,5)),(F(3,4),F(1)),(F(1,4),F(1))]:
    w2=(F(1,3)-b/2)/(a*(a-b));w3=(F(1,3)-a/2)/(b*(b-a))
    if not w3:continue
    a32=1/(6*w3*a)
    methods[f'RK3 a={a},b={b}']=old.method([[],[a],[b-a32,a32]],[1-w2-w3,w2,w3])
def order(m):return 3 if m.startswith('RK3') else st.order(m)
@lru_cache(None)
def profile(t):
    counts=[0]*size(t)
    def loop(x):
        counts[len(x)]+=1
        for c in x:loop(c)
    loop(t);return tuple(counts)
def enhanced(tab,p):
    w=weights(tab);coeff=defaultdict(F)
    for t in trees(p+1):coeff[profile(t)]+=(w(t)-F(1,fac(t)))/sym(t)
    A,b=tab
    # |A|, |b| majorant of exact chain expansion, at |z|=1
    aa=np.abs(np.array(A,float));bb=np.abs(np.array(b,float));P=np.ones(len(b))
    for i in range(len(b)):P[i]+=aa[i,:i]@P[:i]
    aw=weights((tuple(tuple(abs(x) for x in row) for row in A),tuple(abs(x) for x in b)))
    canc=[(float(fac(t)*aw(t)),n) for n in range(1,p+1) for t in trees(n)]
    return dict(monomialCancellation=max(c for c,n in canc),monomialCancellationRoot=max(c**(1/n) for c,n in canc),monomialCancellationMean=float(np.mean([c for c,n in canc])),scalarJetL1=float(sum(abs(x) for x in coeff.values())),scalarJetLinf=float(max(abs(x) for x in coeff.values())),absolutePathMajorant=float(bb@P))
# All exact flows below are autonomous, including clock-augmented ones.
def f(name,y):
    x=y[0]
    if name=='quadratic decay':return (-x*x,)
    if name=='cubic decay':return (-x*x*x,)
    if name=='reciprocal growth':return (1/x,)
    if name=='exponential decay rate':return (gp.exp(-x),)
    if name=='tanh relaxation':return (1-x*x,)
    if name=='state-frequency rotation':
        v=y[1];r=x*x+v*v;return (-r*v,r*x)
    if name=='triangular exponential':
        v=y[1];return (-x,x*x-v)
    if name=='polynomial clock':
        v=y[1];return (gp.mpfr(1),x**5)
    if name=='nonlinear shear':
        v=y[1];return (x,-v+gp.exp(2*x)) # replaced below by exact triangular solvable form
    if name=='coupled scale':
        v=y[1];return (-x,-3*v+2*x)
    raise KeyError(name)
def exact(name,x,t):
    x=tuple(sw.cast(v) for v in x);t=sw.cast(t);a=x[0]
    if name=='quadratic decay':return (a/(1+t*a),)
    if name=='cubic decay':return (a/gp.sqrt(1+2*t*a*a),)
    if name=='reciprocal growth':return (gp.sqrt(a*a+2*t),)
    if name=='exponential decay rate':return (gp.log(gp.exp(a)+t),)
    if name=='tanh relaxation':
        e=gp.exp(2*t);return (((1+a)*e-(1-a))/((1+a)*e+(1-a)),)
    if name=='state-frequency rotation':
        b=x[1];theta=(a*a+b*b)*t;return (a*gp.cos(theta)-b*gp.sin(theta),a*gp.sin(theta)+b*gp.cos(theta))
    if name=='triangular exponential':
        e=gp.exp(-t);return (a*e,e*(x[1]+a*a*(1-e)))
    if name=='polynomial clock':return (a+t,x[1]+((a+t)**6-a**6)/6)
    if name=='coupled scale':
        e=gp.exp(-t);return (a*e,x[1]*e**3+a*(e-e**3))
    raise KeyError(name)
names=['quadratic decay','cubic decay','reciprocal growth','exponential decay rate','tanh relaxation','state-frequency rotation','triangular exponential','polynomial clock','coupled scale']
sw.system=f
initial={}
for n in names:
    initial[n]=[(F(1,2)+F(i,16),) if n in names[:5] else (F(1,2)+F(i,16),F(1,4)+F((3*i)%7,16)) for i in range(8)]
def main():
    base=Path(__file__).resolve().parent
    metrics={m:dict(order=order(m),**scores(tab,order(m)),**enhanced(tab,order(m))) for m,tab in methods.items()}
    (base/'holdout-scores.json').write_text(json.dumps(metrics,indent=2))
    out=[]
    for m,tab in methods.items():
        for n in names:
            for j,x in enumerate(initial[n]):
                for steps in (16,32,64):
                    h=F(1,steps)
                    with gp.context(precision=192):
                        ref,why=sw.solve(n,tab,h,steps,x,192)
                        if why:continue
                        den=norm(tuple(sw.cast(v) for v in x))
                        true=[exact(n,x,h*(i+1)) for i in range(steps)]
                        e=[norm(tuple(a-b for a,b in zip(v,w)))/den for v,w in zip(ref,true)]
                        row=[m,n,j,steps,float(e[0]),float(max(e)),float(e[-1])]
                    for bits in (11,24,53):
                        lo,why=sw.solve(n,tab,h,steps,x,bits)
                        if why:row.extend([None]*6);continue
                        er=sw.error_stats(lo,ref,x);tot=sw.error_stats(lo,true,x)
                        row.extend([er['first'],er['peak'],er['final'],tot['first'],tot['peak'],tot['final']])
                    out.append(row)
        print('holdout',m,flush=True)
    (base/'holdout.json').write_text(json.dumps(out))
if __name__=='__main__':main()
