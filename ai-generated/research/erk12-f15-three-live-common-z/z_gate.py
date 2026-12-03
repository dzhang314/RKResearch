"""True common-z geometry read, before solving any higher taps."""
from arm import ingress,val,I,mul,nodal,prim,card

def solve_z(t,o,extra=False):
    rs,u,x,y,a,b,h,e,w,th=t
    zz=o*0
    P=nodal([zz,rs,u,x,y,h,e])
    G=prim(P,o)
    W=mul([o,-o],[-w,o])
    J=[I([zz]*j+mul(W,P),o,o)for j in range(3)]
    A=[I([zz]*j+mul(W,G),o,o)for j in range(2)]
    den=J[1]*A[0]-J[0]*A[1]
    z=(J[2]*A[0]-J[1]*A[1])/den
    T=t[:8]+[z]+t[8:]
    if extra:
        return T,den
    return T

def evaluate(t,o,sgn,extra=False):
    T,den=solve_z(t,o,True)
    L,G=ingress(T,o,sgn,True)
    F=L+[G["firsthigh"],G["secondhigh"],G["d3test"]]
    G["z_slope"]=den
    G["full"]=T
    if extra:return F,G
    return F
