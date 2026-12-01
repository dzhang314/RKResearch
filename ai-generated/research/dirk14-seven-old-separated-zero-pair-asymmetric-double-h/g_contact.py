"""Independent actual double-h causal read, using only the last three columns."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'dirk14-seven-old-separated-zero-pair-asymmetric-root'))
from root4 import certify

def g_residual(K,ordinary,data):
    u,dd,amp,R,kap,Hu,hz,hv=data
    Z,O=K.Z,K.O
    C=K.check
    val=K.val
    x=(O+u)/2
    heads=ordinary[-1:-4:-1]  # y, z, v in original reverse-column order
    clocks=[(O+w)/2 for w in heads]
    lam=2*(3*x-clocks[0])*(x-clocks[0])/C(3*x*x)
    ratios=[amp*val(R,w)/C((w-u)*kap(w))for w in heads]
    Hf=x*x*x/2
    out=[]
    for j,(v,H) in enumerate(zip(clocks,ratios)):
        f=2*H/C(x*x)
        ss=[v-f,v*v/2-x*f,v*v*v/3+lam*H-x*x*f]
        def moment(p):return sum((a*b for a,b in zip(p,ss)),Z)
        sites=clocks[:j+1]
        coeff=[]
        for k,z in enumerate(sites):
            p=K.pro([[-w,O]for i,w in enumerate(sites)if i!=k])
            m=K.check(val(p,z))
            coeff.append(moment(p)/m)
        b=Hf*f+sum((a*b for a,b in zip(ratios,coeff)),Z)
        out.append(b)
    ry,rz=out[0]/C(ratios[0]),out[1]/C(ratios[1])
    y,z,v=heads
    pred=ry+(rz-ry)*(v-y)/C(z-y)
    return out[2]-pred*ratios[2]

if __name__=="__main__":
    C,r,x,T=certify()
    K,H,rows,data=T
    e=g_residual(K,rows,data)
    assert e.v>0 or e.v<0
    print("Actual independent g=Nᵀh third-last residual is strictly nonzero on common cube.",
          e.v.str(15,radius=False),flush=True)
