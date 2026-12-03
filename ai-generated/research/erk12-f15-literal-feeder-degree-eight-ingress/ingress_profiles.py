"""Exact unprotected original feeder shape; do not claim full ordinary order."""
from tableau import build,dot,ar,nz,zr,val,Z,O,rank
from rooted import graft,multi,phi_stage,phi_vec,size

def rec(name,en,ph):
    A,b,(D,q,old,mu,U,LP,raw,lam,Vs,Us,B)=build()
    v=ph(A)
    bdiff=lambda t:v(t)[16]-v(t)[11]
    k=lambda i:[val(U["K"],u)*u**i for u in old[-4:]]
    nu=sum(Vs[j+2][1]*c for j,c in enumerate(k(3)))
    gam=-nu/nz(B[1][0])
    nz(nu)
    for i in (0,1,2):zr(sum(Vs[j+2][1]*c for j,c in enumerate(k(i))))
    seen=0
    for n,L in enumerate(en(8)[1:],1):
        for t in L:
            zr(bdiff(t));seen+=1
            if n<=7:
                p=[dot(d,v(t)[:15])for d in D]
                zr(v(t)[15]-val(p,raw[0])-gam*p[8])
    check=0
    for t in en(6)[6]:
        rt=(t,())
        zr(bdiff((rt,)));check+=1
    R=U["first_next"]
    assert abs(R)>ar("6.17e-7")
    print(name,"actual prior grade-eight b-equality breadth",seen,"; all",check,"original size-nine unaries on the marked lower parents")
    print(name,"true nonzero K5X^3 action at raw b",nu.str(22),"virtual leading coefficient",gam.str(20))

if __name__=="__main__":
    rec("graft+stage",graft,phi_stage)
    rec("multisets+vectors",multi,phi_vec)
