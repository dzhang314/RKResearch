"""Fixed scalar-attached ninth: exact necessary gates at all four filler choices."""
import importlib.util
from pathlib import Path
from math import prod
from flint import arb as B, arb_poly as P
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("joint_ninth",HERE.parent/"dirk14-eight-old-literal-copy-overlap-nine-scalar"/"replay.py")
j=importlib.util.module_from_spec(spec);spec.loader.exec_module(j)
D,ev,ip,dot,hull,fit,nz=j.D,j.ev,j.ip,j.dot,j.hull,j.polfit,j.nz

def setup(data):
    Y,H,A,mu,_,top,HH,lam,P0,Q0,C0,R0,_=data
    L=[fit(Y[:6],[D(i==k) for i in range(6)]) for k in range(6)]
    p=[fit(Y[:6],[y**k*h for y,h in zip(Y,H)]) for k in range(4)]
    hull0=hull(Y[:6])
    scalar6=[-t for t in hull0[:-1]]
    T=lambda i,x:ev(top[i],x)-mu*top[i][5]*ev(HH,x)/(1+mu*x)
    low=lambda p,y:lam*p[3]+ev(P0,y)*p[4]+ev(C0,y)*p[5]
    diff=[[y**k*h-ev(q,y) for y,h in zip(Y[6:],H[6:])] for k,q in enumerate(p)]
    def gate(t):
        denom=6-low(L[1],t)
        alpha=[ip(L[1],t)/denom,*[-ev(L[1],v)/denom for v in Y[6:]],-ev(L[1],t)/denom]
        req=[ev(Q0,t),ev(R0,t),T(1,t),T(2,t)]
        g=[low(q,t)-v for q,v in zip(p,req)]
        add=lambda vec,s:[u+s*v for u,v in zip(vec,alpha)]
        eq=[add([ip(scalar6,t)-t**7/7,*[ev(hull0,v) for v in Y[6:]],ev(hull0,t)],
                low(scalar6,t)-T(0,t))]
        for k in range(1,4):
            q,e=p[k],t**k
            eq.append(add([ip(q,t)-e*ip(p[0],t),*[v-e*u for v,u in zip(diff[k],diff[0])],
                           e*ev(p[0],t)-ev(q,t)],g[k]-e*g[0]))
        M=[l[1:] for l in eq]
        det=j.det4(M)
        taps=[j.det4([row[:k]+[-e[0]]+row[k+1:] for row,e in zip(M,eq)])/det for k in range(4)]
        h=alpha[0]+dot(alpha[1:],taps)
        mark=ip(p[0],t)+h*g[0]+dot(diff[0],taps[:-1])+taps[-1]*(h-ev(p[0],t))
        return h,mark,det
    return gate

def main():
    scale,data=j.certify()
    Y,hs,_,mu,coef,*_=data
    roots,mass=j.geometry(scale,data)
    shape=[B(0),B(1),scale.v,*[scale.v*y.v for y in Y[2:]],*roots]
    assert len(shape)==len(mass)==14
    gamma=nz(coef[-1].v/scale.v**5)
    gate=setup(data)
    for i,w in enumerate(roots,10):
        wantJ=nz(P.from_roots([v for k,v in enumerate(shape) if k!=i]).integral()(1))
        t=D(w/scale.v)
        want=w*nz((1+mu*t).v)/(gamma*wantJ)
        h,e,det=gate(t)
        e1=h.v-want
        assert 0 not in det.v
        assert 0 not in e1 and 0 not in e.v
        print("Fixed scalar tenth candidate X",w.str(10),
              "det",det.v.str(7),"actual h minus scalar h",e1.str(10),
              "remaining actual marked residual",e.v.str(10))
    print("All four fixed filler choices fail both actual tenth gates, independently of the old-copy assignment.")
if __name__=="__main__":
    main()
