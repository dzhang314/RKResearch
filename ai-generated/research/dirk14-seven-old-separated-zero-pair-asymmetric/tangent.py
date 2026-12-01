"""Outward IFT Schur derivative for the genuine fourth D3 condition."""
from flint import arb,arb_mat,fmpq
from asym_guard import certify,order
from asym import shape,genuine
from jet4 import Jet
q=fmpq
Z,O=Jet(0),Jet(1)
nz=lambda x:x.v>0 or x.v<0

def data(coeff=(1,0,0)):
    _,_,_,m=certify()
    pars=[x.v for x in m[:3]]+[arb(0)]
    p=[Jet(x, [int(i==j)for j in range(4)])for i,x in enumerate(pars)]
    K,H,δ=shape(*p,Z,O,nz,coeff)
    a,b,c=[x.v for x in m[:3]]
    d=δ.v
    D=[i*w for i,w in enumerate(H)if i]
    roots=[-t.sqrt()for t in (d,c,a,b)]+[arb(0)]+[t.sqrt()for t in (b,a,c,d)]
    out=[]
    for r in roots:
        Q=K.val(H,Jet(r))
        df=K.val(D,Jet(r)).v
        assert df>0 or df<0
        out.append(Jet(r,[-x/df for x in Q.g]))
    return K,H,[out[i]for i in order]

def report():
    K,H,r=data()
    for y,z in [(r[-1],r[-2]),(r[-2],r[-1])]:
        for ksite in range(3,7):
            k=r[ksite]
            rr=r[:3]+[v for j,v in enumerate(r[3:7],3)if j!=ksite]+[k,z,y]
            V,_=genuine(K,H,rr)
            F=arb_mat([list(x.g)for x in V])
            J=arb_mat([[F[i,j]for j in range(3)]for i in range(3)])
            w=arb_mat([[F[i,3]]for i in range(3)])
            a=-(J.inv()*w)
            d=F[3,3]+sum((F[3,j]*a[j,0]for j in range(3)),arb(0))
            assert all(x.v.contains(0)for x in V[:3])
            inp=-V[3].v/d if d>0 or d<0 else arb.nan()
            print("Orientation, third-last actual label, D3, tangential dD3/dσ, local predicted step",
                  "y+" if y.v>0 else "y-",ksite,
                  V[3].v.str(9,radius=False),d.str(9,radius=False),inp.str(9,radius=False),flush=True)
            if ksite==3 and y.v<0:
                assert V[3].v>0 and d>arb(q(163,100)) and d<arb(q(164,100))
                assert F.det()>0 or F.det()<0
            if ksite==6 and y.v<0:
                assert d>0 or d<0
                assert F.det()>0 or F.det()<0

if __name__=="__main__":
    report()
