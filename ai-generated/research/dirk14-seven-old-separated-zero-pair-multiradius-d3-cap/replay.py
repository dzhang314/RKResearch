"""The genuine last three column moments after the exact common scalar root."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'dirk14-seven-old-separated-zero-pair-multiradius'))
from root_box import certify,PolyOps,kernel,arb,q

def interval(T):
    C,r,qq,m=T
    a,b,c,d,u=[i.v for i in m[:5]]
    R=[s.v for s in m[5]]
    Z,O=arb(0),arb(1)
    nz=lambda z:z>0 or z<0
    S=lambda z:1 if z>0 else -1 if z<0 else 0
    K,P,ka,q0,qs,psi,F=kernel(a,b,c,d,u,Z,O,nz)
    den=lambda v:K.check(v)
    check=lambda g,t:K.val(g,t)
    # b or c cannot replace d as last pair without failing the earlier actual two-contact condition.
    alt=[]
    for s in (b,c):
        E=u*(1-3*s)+2*s*s
        O1=1+(2*u-3)*s
        x,y=F([E,-O1]),F([-s,Z,O])
        esc=x[0]*y[1]-x[1]*y[0]
        assert nz(esc)
        alt.append(S(esc))
    print("Other choices of the last reflected radius fail the actual quadratic-contact prerequisite",alt,flush=True)
    x=(1+u)/2
    kap=lambda U:K.val(ka,U)
    intg=lambda g,w:K.val([Z]+[v/(i+1)for i,v in enumerate(g)],w)
    cub=lambda a,b,c:K.pro([[-z,O]for z in (a,b,c)])
    allsign=[]
    for r in (d.sqrt(),-d.sqrt()):
        y,z=(1-r)/2,(1+r)/2
        ry=(x-y)*(2*x*x+2*x*y-y*y)/den(x*x)
        lam=2*(3*x-y)*(x-y)/den(3*x*x)
        hZ=x*x*z*z*(3*y-z)/den(12*(x-y)*(y/3-z))
        rz=(x+y+z)*lam-intg(cub(x,y,z),z)/den(hZ)
        a0,a1=(ry+rz)/2,(rz-ry)/den(2*r)
        Hminus=x*x*y*y*kap(-r)/2
        sc=Hminus/den(check(R,-r))
        assert nz(sc)
        signs=[]
        for s in (b,c):
            rr=s.sqrt()
            for U in (rr,-rr):
                v=(1+U)/2
                p=cub(v,y,z)
                hh=sc*check(R,U)/den((U-u)*kap(U))
                dd=(a0+a1*U-(v+y+z)*lam-2*check(p,x)/den(x*x))*hh+intg(p,v)
                assert nz(dd)
                signs.append(S(dd))
        allsign.append(signs)
    print("Actual cubic D3 residual signs at third-last column, both final orientations and both earlier pairs",allsign,flush=True)
    return alt,allsign

if __name__=="__main__":
    interval(certify())
