"""Guards and unsquared true next-row tests on two quadratic-alias polar fibers."""
import importlib.util
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location(
    "move", HERE.parent/"dirk14-boole-quadratic-alias-polynomial-cofactor/replay.py")
move = importlib.util.module_from_spec(spec)
spec.loader.exec_module(move)
five=move.five
B,P,X,O,Z,U = move.B,move.P,move.X,move.O,move.Z,move.U
nz,fit,isolate = move.nz,move.fit,move.isolate
A,ev = five.A,five.ev

FIBERS = [
   ((".95752",".95754"),("-.54916","-.54914")),
   ((".62994",".62996"),("-.45390","-.45388")),
]


def literal(E,F,head,p,num,Lprime,Tprime):
    nodes,hs,rows,s,r,alpha,beta = head
    M = P.from_roots(nodes)
    m = nz(M(F))
    hh = [fit(nodes,[x**j*h for x,h in zip(nodes,hs)])for j in range(3)]
    e = nz(hh[0][5])
    u = hh[0][4]+e*sum(nodes,Z)
    read = []
    for j,H in enumerate(hh):
        lin = r[j](F)-sum((v*t(F)for v,t in zip(H.coeffs(),s)),Z)
        con = -H.integral()(F)+p(F)*((beta if j==2 else Z)-alpha*H[5])
        read.append(P([con,lin]))
    diag = (read[1]-F*read[0])*(1/(e*m))
    third = read[2]-F*F*read[0]-(e*F+u)*m*diag
    assert third.degree()==1
    hh0=-third[0]/nz(third[1])
    first=read[0]-diag*(X-hh[0](F))
    ff=nz(first(hh0))
    cancelled_height=F*U(F)*Tprime/nz(Lprime)
    simple_candidate_gap=nz(hh0-cancelled_height)
    print("unsquared third contrast solves h=",hh0.str(14),
          "; strict remaining first defect",ff.str(14),
          "; guarded height distance to a double root",simple_candidate_gap.str(14))


def build():
    y,B3,ell,F,p,pi,rt,fx,bw,om,T,bx = five.pairing()
    q,h=five.certify(pi)
    headgate=move.gate(q,h)
    a,b,c=headgate[1]
    num=X*U*T
    M4=P.from_roots(q)
    L0=fit(q,[num(x)/nz(v)for x,v in zip(q,h)])
    def aa(p,z):return ev(p.coeffs(),z)
    for (fbr,ebr) in FIBERS:
        x=isolate(T,[fbr],"1e-115")[0]
        Mt,Lt=M4(x),L0(x)
        nz(Mt)
        nz(p(x))
        class Polar:
            def jet(self,v):
                v=A(v,[O,Z,Z,Z])
                qa,qb,qc=[aa(g,v)for g in (a,b,c)]
                dis=qb*qb-4*qa*qc
                h=(-qb-dis.sqrt())/(2*qa)
                return Lt+Mt*(v+(aa(num,v)/h-aa(L0,v))/aa(M4,v)-x)
            def __call__(self,x):
                return self.jet(x).v
            def derivative(self):
                return lambda x:self.jet(x).d[0]
        eq=Polar()
        l,b1=map(B,ebr)
        nz(eq.derivative()((l+b1)/2+B(0,((b1-l)/2).upper())))
        E=isolate(eq,[ebr],"1e-94")[0]
        g,dis,piv,head=move.sixth(q,h,E,p,headgate)
        L=-X**5+fit([*q,E],[num(t)/u+t**5 for t,u in zip([*q,E],[*h,g])])
        assert 0 in T(x) and 0 in L(x)
        lp,tp=nz(L.derivative()(x)),nz(T.derivative()(x))
        print("On lower-height polar fiber E =",E.str(16),"; x =",x.str(16))
        literal(E,x,head,p,num,lp,tp)
    print("Both isolated polar pairs fail a true seventh read with the simple-root height free.")


if __name__=="__main__":
    build()
