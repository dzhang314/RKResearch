"""Exact moving diffuse-D2 causal pencil and fixed four-off scalar attachment."""
from sympy import symbols,Rational as Q,Poly,integrate,cancel,expand
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
import sys

pre=Path(__file__).resolve().parent.parent/"dirk14-eight-old-two-active-copies-six-scalar"
sys.path.insert(0,str(pre))
sp=spec_from_file_location("scalar_base",pre/"replay.py")
base=module_from_spec(sp);sp.loader.exec_module(base)

def exact():
    t,v,z,h=symbols("t v z h")
    J=lambda p:integrate(p,(t,0,v))
    T3=3*v/2
    T4=Q(9,5)*v*v+Q(3,5)*(v-1)*(v-z)/(2-z)
    R0=v/2
    R1=v*v/2-(v-1)*(v-z)/(2*(2-z))
    H=t/6+(z+1)*t*(t-1)*(t-2)/(6*(z-2))
    C=t*(t-1)*(t-2)*(t-z)
    def K(a):
        p=Poly(a,t)
        return p.nth(2)+T3*p.nth(3)+T4*p.nth(4)
    b0=J(t*H)-v*J(H)
    b1=K(t*H)-v*K(H)-R1+v*R0
    Cval=C.subs(t,v)
    G0=J(H)+h*(K(H)-R0)+(h-H.subs(t,v))*(J(C)+h*K(C))/Cval
    g0=J(H)-H.subs(t,v)*J(C)/Cval
    g1=K(H)-R0+(J(C)-H.subs(t,v)*K(C))/Cval
    g2=K(C)/Cval
    clear=g0*b1*b1-g1*b0*b1+g2*b0*b0
    want=-v**3*(z-v)*(v-2)*(v-1)*(z+1)*(v*z-v-z)**2/(800*(z-2)**4)
    assert cancel(clear-want)==0
    w=cancel(z/(z-1))
    hw=z**3*(3*z-5)/(6*(z-1)**3*(3*z+1))
    assert cancel((b0+h*b1).subs({v:w,h:hw},simultaneous=True))==0
    assert cancel(G0.subs({v:w,h:hw},simultaneous=True))==0
    polar={z:Q(3,2),v:Q(3)}
    assert cancel(b0.subs(polar))==cancel(b1.subs(polar))==0
    assert cancel(G0.subs(polar)-(22*h+9)**2/720)==0
    pole={z:-Q(1,3),v:Q(1,4)}
    assert cancel(b1.subs(pole))==0 and cancel(b0.subs(pole))==-Q(33,143360)
    assert cancel(hw.subs(z,Q(5,3)))==0

    point=[Q(0),Q(1),Q(2),z,w]
    hs=[Q(0),Q(1,6),Q(1,3),z**3/6,hw]
    rows=[[Q(0)],[Q(1,2),Q(1,2)],[Q(1,2),Q(1),Q(1,2)],[z/2,0,0,z/2]]
    from math import prod
    a=[]
    for i,x in enumerate(point):
        c=prod(t-y for j,y in enumerate(point)if i!=j)
        a.append(cancel((J(c).subs(v,w)+hw*K(c).subs(v,w))/c.subs(t,x)))
    assert a[-1]==0
    rows.append(a)
    def interp(vals):
        return cancel(sum(u*prod((v-x)/(point[i]-x)for j,x in enumerate(point[1:],1)if i!=j)
                          for i,u in enumerate(vals,1)))
    def dot(a,b):return sum(x*y for x,y in zip(a,b))
    def defect(i,j):return dot(rows[i],[u**j for u in point])-point[i]**(j+1)/(j+1)
    def marked(i,j):return dot(rows[i],[u**j*s for u,s in zip(point,hs)])
    T5=interp([cancel(defect(i,5)/hs[i])for i in range(1,5)])
    R2=interp([cancel(marked(i,2)/hs[i])for i in range(1,5)])
    for i in range(1,5):
        assert len(rows[i])==i+1
        for k,u in enumerate([0*v,0*v,1+0*v,T3,T4,T5]):
            assert cancel(defect(i,k)-hs[i]*u.subs(v,point[i]))==0
        for k,u in enumerate([R0,R1,R2]):
            assert cancel(marked(i,k)-hs[i]*u.subs(v,point[i]))==0
    assert a==list(map(cancel,a))
    assert [r.subs(z,3) for r in a]==[Q(63,128),Q(567,640),Q(81,640),-Q(3,640),0]
    print("Exact moving fourth proper row, true D0–D5 and three marked actions on all five physical reverse rows.")

    # Differences of marks at the next distinct row cancel the unknown self height factor.
    HI=interp([hs[i]/point[i]for i in range(1,5)]).subs(v,t)*t
    def K5(a):
        pp=Poly(a,t)
        return K(a)+T5*pp.nth(5)
    cs=[];ds=[]
    for j,Ri in [(1,R1),(2,R2)]:
        p=Poly((t**j-v**j)*HI,t)
        C5=prod(t-y for y in [*point,v])
        # Only for j=2 can the leading degree-six term occur.
        p=(p-Poly(C5,t)*p.nth(6)).as_expr()
        cs.append(cancel(J(p)))
        ds.append(cancel(K5(p)-Ri+v**j*R0))
    want=v**3*(z-v)*(v-2)*(v-1)*(z+1)*(v*z-v-z)**3/(120*(z-2)**3*(3*z-5)*(3*z+1))
    assert cancel(cs[0]*ds[1]-cs[1]*ds[0]-want)==0
    print("The actual next two mark differences have no separated common root in this moving pencil, including its polar specialization.")

def scalar():
    A,P,Qp,QP,M,QM=base.A,base.P,base.Q,base.QP,base.M,base.QM
    Z,O=A(0),A(1)
    r=Qp(1,1000);U=Qp(1,10**30)
    Xq=QP([0,1]);X=P([0,1])
    a,b=4*r,5*r
    W=Xq*(1-Xq)*(Xq-a)*(Xq-b)
    Xs=[A(r)*A(Qp(s))for s in (1,2,3,"3/2")]
    H=[A(Qp(s))for s in ("1/6","1/3","9/2","9/40")]
    C=base.hull(Xs)
    mus=[base.qi(W*Xq**k)for k in range(10)]
    G=[[mus[i+j]for j in range(5)]for i in range(5)]
    for k in range(1,6):assert QM([v[:k]for v in G[:k]]).det()>0
    sol=QM(G).solve(QM([[-mus[i+5]]for i in range(5)]))
    T0=QP([sol[i,0]for i in range(5)]+[1])
    assert all(base.qi(W*T0*Xq**j)==0 for j in range(5))
    nums=[A(U)*x/base.nz(h)for x,h in zip(Xs,H)]
    rhs=[-sum((z*x**j/base.nz(C.derivative()(x))for z,x in zip(nums,Xs)),Z)for j in range(4)]
    rhs.append(-sum((C[j]*rhs[j]for j in range(4)),Z))
    V=M([[A(u)for u in row]for row in G]).solve(M([[v]for v in rhs]))
    T=P([A(v)for v in T0.coeffs()])+P([V[j,0]for j in range(5)])
    assert T.degree()==5
    bins=[(17,18),(37,38),(59,60),(78,80),(93,94)]
    fill=[base.bisect(lambda x:T(A(x)),Qp(l,100),Qp(u,100),400)for l,u in bins]
    B=base.hull([O,A(a),A(b)])
    sites=[O,Z,A(a),A(b),*Xs,*fill]
    assert len(sites)==13
    for i,x in enumerate(sites):
        for y in sites[:i]:base.nz(x-y)
    Om=X*B*C*T
    assert base.I(Om).is_finite() and base.I(Om).contains(0)
    cofs=[];mass=[]
    for i,x in enumerate(sites):
        D=base.hull([u for j,u in enumerate(sites)if j!=i])
        c=base.nz(base.I(D))
        cofs.append(c);mass.append(base.nz(c/base.nz(D(x))))
    for z,c in zip(nums,cofs[4:8]):assert (z-c).contains(0)
    for j in range(14):
        e=sum((m*x**j for m,x in zip(mass,sites)),Z)-O/(j+1)
        assert e.is_finite() and e.contains(0)
    hh=[*H,*[A(U)*x/base.nz(c)for x,c in zip(fill,cofs[8:])]]
    for u in mass+hh:base.nz(u)
    for j in range(8):
        e=sum((h*m*B(x)*x**j for x,h,m in zip(Xs+fill,hh,mass[4:])),Z)
        assert e.is_finite() and e.contains(0)
    base.nz(sum((h*m*B(x)*x**8 for x,h,m in zip(Xs+fill,hh,mass[4:])),Z))
    ratio=(1-b)/(1-a)
    assert ratio*(ratio-1)*(ratio+1)*(3*ratio-2)*(16*ratio-5)*(
        5*ratio*ratio-5*ratio+1)*(32*ratio*ratio-32*ratio+7)
    base.nz(-(B*B).derivative()(fill[-1]))
    print("At z=3: exact signed degree-13 attachment, five real filler roots and all 13 scalar masses live; true diffuse BP7 cofactor.")

if __name__=="__main__":
    exact()
    scalar()
