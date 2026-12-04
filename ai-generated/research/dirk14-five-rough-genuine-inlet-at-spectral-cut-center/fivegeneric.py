from fivespectralcert import *
from pathlib import Path
import sys
def real_square(h,identdir):
    # Check every genuine inversion made after entering the rational-function / quadratic-algebra proof.
    sys.path.insert(0,str(identdir.parent/'dirk14-seven-row-four-rough-forward-inlet-rigidity'));sys.path.insert(0,str(identdir))
    import sevengatesfinal as s7
    r,x,z=2*O/3,h['y'],h['w'];evals={};divs={};powers=[[O]for i in range(5)]
    val=[r,x,None,z,None]
    def at(p):
        k=str(p)
        if k not in evals:
            a=Z
            for mon,q in p.to_dict().items():
                v=A(q)
                for j,n in enumerate(mon):
                    if n:
                        assert val[j] is not None
                        while len(powers[j])<=n:powers[j].append(powers[j][-1]*val[j])
                        v*=powers[j][n]
                a+=v
            evals[k]=a
        return evals[k]
    def rr(f):return at(f.n)/nz(at(f.d))
    l=s7.ga*s7.f1;m=s7.gb;n=s7.g0/s7.f1;ef=h['fs'][-1]
    htol=lambda v:check(v,'1e-81');htol([rr(l)*ef**2+rr(m)*ef+rr(n),rr(s7.ffx)-h['fs'][1],rr(s7.ffy)-h['fs'][2],rr(s7.ys)-h['z']]);nz(rr(l))
    K=s7.K;div=K.__truediv__;rdiv=K.__rtruediv__
    def safe_div(a,b):
        b=K(b);divs[str(b.n)]=nz(at(b.n));return div(a,b)
    def safe_rdiv(a,b):
        divs[str(a.n)]=nz(at(a.n));return rdiv(a,b)
    K.__truediv__=safe_div;K.__rtruediv__=safe_rdiv
    try:
        import eightidentity as g
        for i in range(6):assert g.verify(i)==(True,True)
    finally:K.__truediv__=div;K.__rtruediv__=rdiv
    print('exact square identity: all six bounded-degree specializations; distinct rational denominators checked at physical box',len(divs))
