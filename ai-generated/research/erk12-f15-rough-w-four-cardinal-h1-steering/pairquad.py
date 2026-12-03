"""Guarded joint quadratic elimination of the safe and H1 equations in the actual feed."""
from dep import val,I,mul,nodal,card,prim,add,scale,c2root,eq
from rough import c2quad,det3,det2

def pairq(t,o,target=0):
    rho,u,x,y,a,b,h,e,z,w,th=t
    zz=o*0;old=[zz,rho,u,x,y,h,e,z,w];raw=[a,b,w,o]
    K=nodal(old); K5=nodal(old[:5]);A=o-a;B=o-b;S=o-w
    Ka,Kb=val(K,a),val(K,b)
    (p,q,r),data=c2quad(t,o,True)
    la,lb,r0,r1,rb,C,m=data
    CA=scale(card(raw,0),o/la)
    CB=scale(card(raw,1),o/lb)
    CC=mul([o,-o],nodal([a,b]))
    l0=card(old,7);l1=card(old,8);l2=prim(mul(K5,[-h,o]),o)
    def mom(X):return [I(mul(X,Y),o,o)for Y in (l0,l1,l2)]
    c,a0,b0=map(mom,(CC,CA,CB))
    top=[l0[8],l1[8],zz]
    D0=det3([c,b0,a0]);D1=det3([c,a0,top]);D2=det3([c,b0,top])
    E0=det2(c[:2],a0[:2]);E1=det2(c[:2],b0[:2])
    k2=-Ka*D1-target*(a-b)*E0
    k1=rb*((a-b)*D0-Ka*D2-Kb*D1-target*(a-b)*E1)
    k0=-rb*rb*Kb*D2
    hp,hq,hr=k2*r1*r1,(2*k2*r0+k1)*r1,(k2*r0+k1)*r0+k0
    return (p,q,r),(hp,hq,hr)

def elim(t,o,target=0):
    (p,q,r),(l,m,n)=pairq(t,o,target)
    g=p*m-l*q
    d=(l*r-p*n)/g
    F=(p*d+q)*d+r
    return d,F,g
