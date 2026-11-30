"""Known-contact factor division for the true scalar-prescribed physical tenth."""
import importlib.util
from pathlib import Path
from itertools import combinations
from flint import arb as B, arb_poly as P

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("joint_ninth_for_tenth",HERE.parent/"dirk14-eight-old-literal-copy-overlap-nine-scalar"/"replay.py")
j=importlib.util.module_from_spec(spec);spec.loader.exec_module(j)
Z=P([0,1])
Z0=P([])
def inc(x):
    return P([a.v for a in x])
def nz(x):
    assert 0 not in x,x
    return x

def cproject(A,pair):
    a,b=pair
    c7,c8=[q[7] for q in A],[q[8] for q in A]
    piv=nz(c7[a]*c8[b]-c8[a]*c7[b])
    res=[]
    for i in range(len(A)):
        if i in pair:continue
        t=c7[i]*c8[b]-c8[i]*c7[b]
        u=c7[a]*c8[i]-c8[a]*c7[i]
        res.append((i,piv,t,u))
    return res

def divided(p,c):
    q,r=divmod(p,c)
    # Exact zero is a proved genuine contact identity. This independent
    # interval test only checks consistency of the evaluated coefficients.
    assert all(0 in v for v in r.coeffs())
    return q

def build(scale,data,piv=(0,1)):
    ys,hs,aa,mu,ps,top,H6,lam,P0,Q0,C0,R0,_=data
    y,h=[s.v for s in ys],[s.v for s in hs]
    s=nz(scale.v)
    u=Z*mu.v+1
    gp=[B(0),B("1/6"),*([B(0)]*7)]
    al=[j.D(z) for z in y]
    pm=[inc(j.polfit(al,[j.D(x) for x in raw])) for raw in [gp,*[
        [t**k*v for t,v in zip(y,h)] for k in range(4)]]]
    print("raw first-nine high-coordinate pivot",piv,
          (pm[piv[0]][7]*pm[piv[1]][8]-pm[piv[0]][8]*pm[piv[1]][7]).str(12))
    coeff=cproject(pm,piv)
    off=y[2:]
    hull8=P.from_roots([y[0],*off])
    # W = X(X-1) L_X P_s. Using P_s rather than its monic normalization
    # cancels the scalar density leading coefficient in h= n/m exactly.
    W=Z*(Z-1)*P.from_roots([x*s for x in off])*inc(ps)
    assert W.degree()==14
    m=P([s**i*sum(W[k]/(k-i) for k in range(i+1,15)) for i in range(14)])
    n=Z*u*s**6
    for i,t in enumerate(y):
        if i==1:continue
        assert 0 in n(t)/nz(m(t))-h[i]
    N6,N2,N3=[u*inc(q)-inc(H6)*(mu.v*q[5].v) for q in top]
    targets=[u,inc(Q0)*u,inc(R0)*u,N2,N3]
    K=lambda p:u*(lam.v*p[3]+inc(P0)*p[4]+inc(C0)*p[5])+N6*p[6]
    own=[Z0,*[n*Z**k for k in range(4)]]
    Delta=[u*(q-m*p) for q,p in zip(own,pm)]
    R=[n*(v-K(p))-m*u*p.integral() for v,p in zip(targets,pm)]
    a,b=piv
    r,d=[],[]
    for i,Pab,Ai,Bi in coeff:
        r.append(divided(R[i]*Pab-R[a]*Ai-R[b]*Bi,hull8))
        d.append(divided(Delta[i]*Pab-Delta[a]*Ai-Delta[b]*Bi,hull8))
    g=coeff[0][1]
    def vals(t,p=0):
        mm=nz(m(t))*nz(u(t))*g
        ds=nz(d[p](t))
        alpha=r[p](t)/ds
        f=[(v(t)-alpha*q(t))/mm for i,(v,q) in enumerate(zip(r,d)) if i!=p]
        return f,alpha,ds/mm
    return vals,m,n,hull8

def main():
    s,data=j.certify()
    y=[t.v for t in data[0]]
    roots,_=j.geometry(s,data)
    val,m,n,hull=build(s,data)
    for x in roots:
        t=x/s.v
        H=nz(hull(t))
        f,d,z=val(t)
        assert any(0 not in a for a in f)
        print("actual filler X",x.str(10),"ordinary hull",H.str(8),"D pivot",z.str(8),
              "two normalized original gates",*[a.str(13) for a in f])
    # This is a limit of the quotient, not a permitted repeated tenth.
    f,d,z=val(y[3])
    assert any(0 not in a for a in f)
    print("Divided-gate values at the u contact (limit only):",*[a.str(13) for a in f],"D pivot",z.str(9))

if __name__=="__main__":
    main()
