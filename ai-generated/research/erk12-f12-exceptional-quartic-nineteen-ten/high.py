"""Original affine high quotient and the T-basis cubic remainder parameterization."""
import prerequisite
from geometry import add,mul,sc,val,I,dv
def high_tri(R,alpha,beta,G,O):
    # Y=1-X; J5(1-Y)=-J5(Y); G=c-R*alpha.
    j=[O*a/b for a,b in ((1,132),(-5,33),(10,11),(-25,11),(5,2),(-1,1))]
    C=O/5-beta
    def k(i):return R*(O/(i+2)-beta)+alpha
    def l(i):return beta-O/(i+2)
    v0=C*j[0]/G
    v1=(C*j[1]-k(0)*v0)/G
    v2=(C*j[2]-k(1)*v1-l(0)*v0)/G
    g3=G+k(2)*v2+l(1)*v1-C*j[3]
    g4=k(3)+l(2)*v2-C*j[4]
    amp=(G+R*alpha)/C
    W=[v0,v1,v2,O]
    D=[O*0]+[v/(i+2)for i,v in enumerate(W)]
    Q=sc(add(D,sc(mul([alpha,beta],W),-O)),1/C)
    return (g3,g4),Q,amp
