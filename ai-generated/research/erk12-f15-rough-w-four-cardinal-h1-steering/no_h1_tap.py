"""Original H1 via the guarded C/B cofactor of the actual z/w pair."""
from dep import val,I,mul,nodal,card,prim,add,scale
from rough import det3,det2

def formulas(t,o,extra=False):
    rho,u,x,y,a,b,h,e,z,w,th,dp=t
    zz=o*0
    old=[zz,rho,u,x,y,h,e,z,w];raw=[a,b,w,o]
    K=nodal(old); K5=nodal(old[:5]);y0=nodal(old[:-1])
    A=o-a;B=o-b;S=o-w
    Ka,Kb=val(K,a),val(K,b)
    la=I(mul(K,nodal([b,o])),o,o)/(Ka*(a-b)*(a-o))
    lb=I(mul(K,nodal([a,o])),o,o)/(Kb*(b-a)*(b-o))
    Mwa=A*A*(3*B-2*A)/(2*S*B)+dp
    Mba=(A*A/2-S*Mwa)/B
    qa=la*(B*B*Mba+S*S*Mwa-A**3/3)
    qb=lb*B*B*(S/2-B/3)
    Q=qa*Ka+qb*Kb
    va=Q/(qa*(a-b))
    r=(qa*a*Ka+qb*b*Kb)/Q
    k7=a+b+K[8]-r
    CA=scale(card(raw,0),o/la)
    CB=scale(card(raw,1),o/lb)
    C=mul([o,-o],nodal([a,b]))
    B=add(scale(CA,qa),scale(CB,qb))
    FC=lambda p:I(mul(C,p),o,o)
    FB=lambda p:I(mul(B,p),o,o)
    HA=lambda p:I(mul(CA,p),o,o)-va*(p[8] if len(p)>8 else zz)
    Qw=card(old,8)
    Qz=card(old,7)
    R0=prim(mul(K5,nodal([h,e])),o)
    R1=add(prim(y0,o),scale(K,-o/9))[:-1]
    G0=prim(mul(K5,[-h,o]),o)
    m=FC(R0)/FC(Qw)
    Gh=add(G0,scale(Qw,-m/(z-e)))
    M=[[f(Qz),f(Qw),f(Gh)]for f in (FC,FB,HA)]
    ED=det2(M[0][:2],M[1][:2])
    hh=det3(M)/ED
    P=HA(R1)+(a+b-w-r)*(HA(R0)-m*HA(Qw))+Ka/9+va*(k7/8-K[8]/9)
    if extra:return hh,P,ED
    return hh
