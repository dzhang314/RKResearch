"""Scalar E2 expression before the h/e/z feature solves (original raw terms included)."""
from sensitive import G
from rough import val,I,mul,nodal,card,prim,add,scale,c2root,eq

def simple(t,o):
    rho,u,x,y,a,b,h,e,z,w,th,dp=t
    zero=o*0
    old=[zero,rho,u,x,y,h,e,z,w]
    K=nodal(old); K5=nodal(old[:5]); W=nodal(old[:-1])
    A=o-a;B=o-b;S=o-w
    KA,KB=val(K,a),val(K,b)
    LA=I(mul(K,nodal([b,o])),o,o)/(KA*(a-b)*(a-o))
    LB=I(mul(K,nodal([a,o])),o,o)/(KB*(b-a)*(b-o))
    M=A*A*(3*B-2*A)/(2*S*B)+dp
    beta=LA*(A*A/2-S*M)/(B*LB)
    qa=LA*(A*A*(B/2-A/3)+S*(S-B)*M)
    qb=LB*B*B*(S/2-B/3)
    Q=qa*KA+qb*KB
    va=Q/(qa*(a-b))
    rr=(qa*a*KA+qb*b*KB)/Q
    XZ=a+b-w-rr
    T=[o,-o]
    CF=mul(T,nodal([a,b]))
    raw=[a,b,w,o]
    BF=add(scale(card(raw,0),qa/LA),scale(card(raw,1),qb/LB))
    Cw=scale(W,o/val(W,w))
    Z0=prim(mul(K5,nodal([h,e])),o)
    Z1=add(prim(W,o),scale(K,-o/9))[:-1]
    mom=lambda U,V:I(mul(U,V),o,o)
    return (mom(BF,Z1)+XZ*(mom(BF,Z0)-mom(BF,Cw)*mom(CF,Z0)/mom(CF,Cw))
            +Q/9-qb*beta*va)
