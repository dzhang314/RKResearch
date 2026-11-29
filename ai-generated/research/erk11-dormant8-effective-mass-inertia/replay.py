from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
import flint
from math import prod
import sys
root=Path(__file__).resolve().parents[1]
path=root/'erk11-q10-dormant8-calibrated-carrier-clock'/'replay_erk11_dormant8_calibrated_carrier_clock.py'
ss=spec_from_file_location('u',path);u=module_from_spec(ss);ss.loader.exec_module(u)
F=flint.fmpq;Poly=flint.fmpq_poly;Z=flint.fmpz_poly;R=flint.arb;RP=flint.arb_poly
I,G,Pi,q,op,gs=u.opposite_anchors()
H,S,zD,zN,Dh,r0,r1,l0,l1,AR,AL,*_=I
X=RP([0,1]);Y=1-X
fn={}
for t in [*I,*gs,*q,*op,Pi]:
    v=t.to_dict();degree=t.degrees()
    fn[id(t)] = [Poly([v.get((i,j),0) for i in range(degree[0]+1)]) for j in range(degree[1]+1)]
def specialize(t,x):
    return Poly([v(x) for v in fn[id(t)]])
def mrun(K,r,x):
    y=K(0)
    for v in reversed(r):y=y*x+K(v)
    return y
def sg(x):
    return +1 if x>0 else -1 if x<0 else 0
def evaluate(t,a,b):
    return mrun(R,[mrun(R,c,a) for c in fn[id(t)]],b)
def numeric(aa,bb,full=False):
    b=R(bb);a=R(aa);d=1-b
    ee=lambda t:evaluate(t,a,b)
    h,w,zd,zn,delta,rs0,rs1,ls0,ls1,ar,al=[ee(t) for t in I[:11]]
    s=w/h;z=zn/zd
    b8=a**5*h**8*ar/(s*(s-a)*delta);rho=b8*s*(1-s)*(s-a)*(s-d)
    Q=RP([ee(f) for f in q])
    O=X*(X-1)*(X-a)*(X-d);OQ=O*Q
    def V(t):
        # Exact divided difference, without invoking any floating polynomial division.
        return mrun(R,[sum((OQ[j]/(j-i) for j in range(i+1,9)),R(0)) for i in range(8)],t)-rho*Q(s)/(t-s)
    B0,BA,BD,B1=[V(t)/(prod(t-y for j,y in enumerate([0,a,d,1]) if j!=i)*Q(t)) for i,t in enumerate([R(0),a,d,R(1)])]
    mass=[B0,BA,b8,BD,B1]
    dd=1/B0-36
    def side(w,l0,l1,Q):
        U=8*l0*l1*Q(w/2);W=w**3*l0*l1*Q[4];T=2*(l0*Q(w)+l1*Q[0]);B=-2*w*l1*Q[0]
        A=w**3*l0*l1*(Q[3]+3*w*Q[4]/2)+U+(l0-l1)*T;qA=A/B
        p=(U+(X-w/2)*(T*qA-W))*(1/(w*w*l0*l1))
        H=-2*(X-w/2)*(w*l0-(l0-l1)*X+qA*X*(X-w))*(1/(w*w*l0))
        CA=w*l0;CB=-(l0-l1)-qA*w
        disc=CB*CB-4*qA*CA
        g=(-CB+disc.sqrt())/(2*qA);j=(-CB-disc.sqrt())/(2*qA)
        return p,H,[w/2,g,j],disc
    P,hL,cl,dl=side(a,ls0,ls1,Q);PR0,hR0,cr,dr=side(b,rs0,rs1,Q(Y))
    hR=hR0(Y);cr=[1-v for v in cr];PR=PR0(Y);kap=P(z)/PR(z)
    nodes=cl+cr+[s,z,a,d];sing=cl+cr+[s,z]
    xi=-P[0]/P[1]
    neg=sum(sg(m)==-1 for m in mass)
    if full:
        mp=lambda t:t**5/5-a*t**4/2+a*a*t**3/3
        def K(a,b):
            AA=[R(1),2*a-1];BB=[R(1),2*b-1]
            for k in range(1,5):
                AA.append(((2*k+1)*(2*a-1)*AA[-1]-k*AA[-2])/(k+1))
                BB.append(((2*k+1)*(2*b-1)*BB[-1]-k*BB[-2])/(k+1))
            return sum(((2*j+1)*AA[j]*BB[j] for j in range(6)),R(0))
        cross=mp(s)*(-K(0,a))-mp(a)*(-K(0,s))
        norm=mp(s)**2*(1/BA-K(a,a))+2*mp(a)*mp(s)*K(a,s)+mp(a)**2*(1/b8-K(s,s))
        residual=dd*norm-cross**2
        return nodes,xi,mass,dd,neg,dl,dr,residual,(s,z,hL,hR,kap,Q,P)
    return nodes,xi,mass,dd,neg,dl,dr

def certificate(a, blo, bhi, pole_bounds, d_bounds, bad_ones):
    flint.ctx.prec=940
    eps=F(1,10**190)
    aa=R(a-eps).union(R(a+eps)); bb=R(blo).union(R(bhi))
    left=evaluate(Pi,aa,R(blo));right=evaluate(Pi,aa,R(bhi))
    assert sg(left)*sg(right)==-1
    fixed=specialize(Pi,a)
    assert sg(fixed(blo))==sg(left) and sg(fixed(bhi))==sg(right)
    # Sign of the b-derivative on the entire rectangle gives a unique graph.

    mid=(blo+bhi)/2
    local=specialize(Pi,a).derivative()(Poly([mid,1]))
    shift=bb-R(mid)
    dlo=mrun(R,local,shift)
    mix=[j*mrun(R,row.derivative(),aa) for j,row in enumerate(fn[id(Pi)]) if j]
    corrected=dlo+(aa-R(a))*mrun(R,mix,bb)
    assert sg(corrected)==sg(right)

    guards=gs+op
    assert all(sg(evaluate(v,aa,bb)) for v in guards)
    nodes,xi,mass,dd,neg,dl,dr,resid,reading=numeric(aa,bb,True)
    assert d_bounds[0]<dd<d_bounds[1] and dd>0 and neg>=2 and resid<0
    assert all(mass[j]<0 for j in bad_ones)
    assert all(x>0 and x<1 and sg(x-R(F(1,2))) for x in nodes)
    assert all(sg(x-y) for i,x in enumerate(nodes) for y in nodes[i+1:])
    assert R(pole_bounds[0])<xi<R(pole_bounds[1]) and sg(xi-R(F(1,2)))
    assert all(sg(xi-x) for x in nodes)
    assert sg(dl)==sg(dr)==1
    s,z,hL,hR,kap,Q,P=reading
    aI=aa;bI=bb;dI=1-bb
    assert all(sg(Q(x)) for x in [R(0),R(1),*nodes,xi])
    assert sg(P[1]) and sg(Q[4]) and sg(hL[3]) and sg(hR[3]) and sg(kap)
    assert sg(hL(R(1))) and sg(hR(R(0)))
    ell0,ell1,rho0,rho1=[evaluate(v,aa,bb) for v in [l0,l1,r0,r1]]
    XL=Q[0]-(Q[0]+ell0*Q(aI)/ell1)*X*(1/aI)
    XR=Q(1)-(Q(1)+rho0*Q(dI)/rho1)*Y*(1/bI)
    assert all(sg(XL(x)) for x in [aI,dI,s,z,R(1),aI/2])
    assert all(sg(XR(x)) for x in [aI,dI,s,z,R(0),1-bI/2])
    # True opposite pairing uses the same left seventh row in numerator and denominator.
    L7=[ell0*(i+1)*aI**i-(ell1 if i==0 else 0) for i in range(5)]
    def port(x):
        return 210*sum((L7[i]*u.N[i][j]*(1-x)*x**j
                        for i in range(5) for j in range(5)),R(0))
    assert sg(-port(s)/port(dI))
    def disp(v,digits=9):return v.str(digits)
    print('CERTIFIED',a,'± 10^-190','b bracket',blo,bhi,'Pi edge signs',sg(left),sg(right),
          'nonzero geometric checks',len(guards),'bad mass indices',bad_ones,flush=True)
    print('  ordered active clocks',[disp(x) for x in sorted(nodes)],'pole',disp(xi),
          'D',disp(dd),'effective masses',[disp(x) for x in mass],'new rank difference',disp(resid),flush=True)
if __name__=='__main__':
    d=10**35
    cases=[
      (F(3,4),F(28493734131365624164378107156447666,d),F(28493734131365624164378107156447667,d),(F(65,100),F(66,100)),(3,4),[3,4]),
      (F(3,10),F(79257436982991489603692343216733546,d),F(79257436982991489603692343216733547,d),(F(80,100),F(81,100)),(213,214),[1,2])]
    for row in cases:certificate(*row)
