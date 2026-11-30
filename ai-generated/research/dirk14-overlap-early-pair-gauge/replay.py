"""An exact rank-one early-swap gauge, replayed on the actual joint ninth."""
import importlib.util
from pathlib import Path
from math import prod
from flint import arb as B
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("joint_for_gauge",HERE.parent/"dirk14-eight-old-literal-copy-overlap-nine-scalar"/"replay.py")
j=importlib.util.module_from_spec(spec)
spec.loader.exec_module(j)
D,ev,dot,hull=j.D,j.ev,j.dot,j.hull

def main():
    Q=j.Q
    c,h,aa,*_=j.old.m.make5()
    assert c[:4]==[0,1,Q(3,2),2]
    assert h[3]==Q(8,45) and aa[3][2]==Q(16,45)
    w=[1/prod(y-x for idx,x in enumerate(c[:4]) if idx!=i) for i,y in enumerate(c[:4])]
    k0=[v*(-aa[3][2]/h[3])/w[2] for v in w]
    assert k0==[Q(-1,4),Q(3,2),Q(-2),Q(3,4)]
    assert [sum(a*y**i for a,y in zip(k0,c[:4])) for i in range(4)]==[0,0,0,Q(3,4)]
    assert aa[3][2]+h[3]*k0[2]==0
    ga=1+k0[1]/6
    assert ga==Q(5,4)
    print("Exact early gauge k=(-1/4,3/2,-2,3/4), Moment degrees 0,1,2 kill; gamma=5/4.")
    s,data=j.certify()
    Y,H,A,mu,ps,top,head,la,P,Q1,C,R,det=data
    G=[D(0),D(j.b("1/6")),*([D(0)]*7)]
    k=[D(j.b(v)) for v in k0]+[D(0)]*5
    ga=D(j.b(ga))
    p=[0,1,3,2,4,5,6,7,8]
    perm=lambda y:[y[i] for i in p]
    Y1,H1,G1=perm(Y),perm([ga*v for v in H]),perm(G)
    row=lambda i,k_: (A[i][k_] if k_<len(A[i]) else D(0))+H[i]*k[k_]
    nr=[[row(i,l) for l in p] for i in p]
    assert all(0 in nr[i][l].v for i in range(9) for l in range(i+1,9))
    T=lambda k,x:ev(top[k],x)-mu*top[k][5]*ev(head,x)/(1+mu*x)
    for i,a in enumerate(nr):
        y,h,g=Y1[i],H1[i],G1[i]
        scal=[la,ev(P,y),ev(C,y),T(0,y)]
        targets=[y,y*y/2,y**3/3+g]
        for n,(r,cg) in enumerate(zip(scal,[D(j.b("3/2")),D(j.b("9/5")),D(2),D(j.b("15/7"))]),3):
            t=dot(k,[u**n for u in Y])
            targets.append(y**(n+1)/(n+1)+cg*g+h*(r+t)/ga)
        assert all(0 in (dot(a,[u**n for u in Y1])-r).v for n,r in enumerate(targets))
        assert 0 in (dot(a,G1)-g/2-h).v
        tars=[ev(Q1,y),ev(R,y),T(1,y),T(2,y)]
        for n,r in enumerate(tars):
            res=dot(k,[u**n*v for u,v in zip(Y,H)])
            assert 0 in (dot(a,[u**n*v for u,v in zip(Y1,H1)])-h*(r+res)).v
    ne=[-y*(1+mu*y)/(hh*prod(y-v for ii,v in enumerate(Y1[2:]) if ii!=i))
        for i,(y,hh) in enumerate(zip(Y1[2:],H1[2:]))]
    mm=[sum(w*ev(p,s*y) for y,w in zip(Y1[2:],ne)) for p in j.JAC]
    assert 0 in mm[6].v
    coeff=[sum(mm[i]*j.JAC[i][k]/j.NORMS[i] for i in range(k,6)) for k in range(6)]
    assert 0 in ev(coeff,s).v
    assert all(0 in (a0*ga-b0).v for a0,b0 in zip(coeff,ps))
    print("Swapped physical chronology (0,1,2,3/2,...): 108 original read enclosures; identical scalar shape after the exact inverse scale.")
if __name__=="__main__":
    main()
