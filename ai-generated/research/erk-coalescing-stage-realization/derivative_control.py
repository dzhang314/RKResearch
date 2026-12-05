"""Direct four-stage stencil versus a smooth limiting two-derivative implementation. Benign exact-flow controls."""
from pathlib import Path
import gmpy2 as G
import json,math,itertools
mp=G.mpfr;Q=G.mpq;B=Path(__file__).resolve().parent
def model(name):
    if name=='nonlinear-rotation':
        # omega=1+|y|^2, so omega is a first integral and the material derivative is -omega^2 y.
        def f(t,y):
            x,v=y;o=1+x*x+v*v;return (-o*v,o*x)
        def df(t,y,k):
            x,v=y;o=1+x*x+v*v;return (-o*o*x,-o*o*v)
        y=(Q(3,5),Q(1,5))
        def exact(t):
            x,v=map(mp,y);o=1+x*x+v*v;z=o*t
            return (x*G.cos(z)-v*G.sin(z),x*G.sin(z)+v*G.cos(z))
    elif name in ('forced-rational','forced-quadratic'):
        if name=='forced-rational':
            g=lambda t:1/(1+t);gp=lambda t:-1/(1+t)**2;gpp=lambda t:2/(1+t)**3;y=(Q(1),)
        else:
            g=lambda t:t*t/6;gp=lambda t:t/3;gpp=lambda t:mp(1)/3;y=(Q(0),)
        def f(t,y):return (-3*(y[0]-g(t))+gp(t),)
        def df(t,y,k):return (-3*(k[0]-gp(t))+gpp(t),)
        def exact(t):return (g(t),)
    return y,f,df,exact
def solve(name,n,q,eps,kind):
    with G.context(precision=q):
        y,f,df,_=model(name);y=tuple(map(mp,y));h=mp(1)/n;v=mp(eps) if eps is not None else None
        for j in range(n):
            t=h*j;k=f(t,y)
            if v is None:d=tuple(h*a for a in df(t,y,k))
            else:
                k2=f(t+h*v,tuple(x+h*(v*u) for x,u in zip(y,k)))
                if kind=='backward-cancel':d=tuple((r-z)/v for r,z in zip(k2,k))
            if kind in ('analytic','backward-cancel'):
                yy=tuple(x+h*(z/2+w/8) for x,z,w in zip(y,k,d));k3=f(t+h/2,yy)
                ye=tuple(x+h*(2*b-a-dc/2) for x,a,b,dc in zip(y,k,k3,d))
            else:
                # Direct tableau, with its exact stage abscissae 0,v,1/2,1 supplied independently.
                a32=1/(8*v);a31=mp(1)/2-a32;a42=-1/(2*v);a41=-1-a42
                yy=tuple(x+h*(a31*z+a32*w) for x,z,w in zip(y,k,k2));k3=f(t+h/2,yy)
                ye=tuple(x+h*((a41*z+a42*w)+2*r) for x,z,w,r in zip(y,k,k2,k3))
            k4=f(t+h,ye);b1=mp(1)/6;b3=mp(2)/3
            y=tuple(x+h*((b1*u+b3*v)+b1*w) for x,u,v,w in zip(y,k,k3,k4))
            if not all(G.is_finite(x) and abs(x)<mp('1e12') for x in y):return None
        return y
def rms(u,v):
    if u is None or v is None:return None
    with G.context(precision=256):return float(G.sqrt(sum((x-y)**2 for x,y in zip(u,v))/len(v)))
def main():
    rr=[];checks={}
    for name in ('nonlinear-rotation','forced-rational','forced-quadratic'):
        with G.context(precision=256):target=model(name)[3](mp(1))
        for n in (16,64):
            lin=solve(name,n,256,None,'analytic');pe=rms(lin,target)
            checks[name+'/'+str(n)]=pe
            for u,knd in [(None,'analytic')]+[(k,kind) for k,kind in itertools.product((3,9,16,24,40,56),('direct','backward-cancel'))]:
                e=Q(1,2**u) if u else None
                ref=lin if e is None else solve(name,n,256,e,'direct')
                if e is not None:assert rms(ref,solve(name,n,256,e,'backward-cancel'))<1e-55
                for q in (11,24,53):
                    y=solve(name,n,q,e,knd);rr.append([name,n,q,u,knd,rms(y,target),rms(y,ref),rms(ref,lin)])
    obj=dict(schema=['case','steps','bits','k in eps=2^-k, null at limit','implementation','total_physical_error','same_method_roundoff','mathematical_distance_to_limit'],high_precision_limiting_method_RMS=checks,rows=rr,
             safe_guard='If any state exceeds 1e12 in these bounded controls, stop and retain null as failed.')
    (B/'derivative-control.json').write_text(json.dumps(obj,indent=None,allow_nan=False,separators=(',',':'))+'\n')
    print(checks,'failures',sum(r[5] is None for r in rr))
    for r in rr:
        if r[1:3]==[64,53] and (r[3] is None or r[3]==56):print(r)
if __name__=='__main__':main()
