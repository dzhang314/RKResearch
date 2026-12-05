"""Exact phase holdout for the telescope in two-stage order-two RK."""
from pathlib import Path
import json,gmpy2 as g
def run():
    F=g.mpfr;dt=F(4)*g.const_pi()/g.sqrt(3)
    def fld(u):
        w=1+u[0]/2;return -w*u[1],w*u[0]
    def I(u):return u[0]**2+u[1]**2
    out=[]
    for name,a in [('midpoint',F(1)/2),('Heun',F(1))]:
        for frac in (F(1)/2,F(1)):
            T=dt*frac;ytrue=(-1,0) if frac<1 else (1,0);target=(1-a)*(I(fld(ytrue))-I(fld((F(1),F(0)))))/2
            for N in (32,64,128,256,512,1024,2048):
                h=T/N;y=(F(1),F(0));sgn=[0,0];sup=F(0)
                for _ in range(N):
                    k=fld(y);l=fld(tuple(x+a*h*z for x,z in zip(y,k)));u=tuple(x+h*((1-1/(2*a))*z + w/(2*a)) for x,z,w in zip(y,k,l));dif=I(u)-I(y)
                    if dif>0:sgn[0]+=1
                    if dif<0:sgn[1]+=1
                    if a==1:sup=max(sup,abs(dif-h*h*I(tuple(w-z for z,w in zip(k,l)))/4))
                    y=u
                assert sup<F('1e-51')
                if a==1:assert sgn[1]==0
                out.append(dict(name=name,period_fraction=float(frac),N=N,scaled_drift=float((I(y)-1)/h**2),leading_telescope=float(target),position_error=float(g.sqrt(sum((u-z)**2 for u,z in zip(y,ytrue)))),positive=sgn[0],negative=sgn[1]))
    return out
if __name__=='__main__':
    with g.context(precision=208):r=run()
    Path(__file__).with_name('circle.json').write_text(json.dumps(r,separators=(',',':'))+'\n')
    print(*[v for v in r if v['N']==2048],sep='\n')
