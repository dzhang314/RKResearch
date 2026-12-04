from itertools import permutations
from pathlib import Path
import sys
BASE=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(BASE/"erk12-nineteen-protected-four-four-nonneutral-stationary-one-raw-cubic-spectrum"))
from replay import K,roots,monic,J
from polynomial import P0,T,ONE
from replay import compute,derivative

def mod(g,f):return P0(g).div(f)[1]
def calc_one(p,e,a,pr,hull,case,ds):
 true1=J((T*p).c,e);true2=J((T*T*p).c,e);s=true2/true1
 F1=[J((p*T*(T-s)).c,z) for z in pr]
 F0=[mod(z**5/5-T*z**4+4*T*T*z**3/3,hull) for z in pr]
 F2=[mod(z**6/30-T*z**5/5+T*T*z**4/3,hull) for z in pr]
 h=[(F1[(i+1)%3]*F2[(i+2)%3]-F1[(i+2)%3]*F2[(i+1)%3]) for i in range(3)]
 wp=[derivative(p)(z) for z in pr]
 nexts=[mod(wp[i]*h[i]*ds[i],hull) for i in range(3)]
 if case=='four':
    u,v,w=nexts;x,y,z=pr
    G=mod((u-v)*(v*y-w*z)-(v-w)*(u*x-v*y),hull)
 else:
    def cardinal(vals):
        result=[P0(0),P0(0),P0(0)]
        for i in range(3):
            j=(i+1)%3;k=(i+2)%3
            for l,b in enumerate([pr[j]*pr[k],-pr[j]-pr[k],K(1)]):result[l]+=vals[i]*b/wp[i]
        return [mod(g,hull) for g in result]
    H=cardinal([mod(nexts[(i+1)%3]*nexts[(i+2)%3],hull) for i in range(3)])
    G0=cardinal([mod(F0[i]*ds[(i+1)%3]*ds[(i+2)%3],hull) for i in range(3)])
    a0,a1,a2=H;b0,b1,b2=G0
    A=mod(a2*b0-a0*b2,hull);B=mod(a2*b1-a1*b2,hull);C=mod(a1*b0-a0*b1,hull)
    G=mod(A*A-B*C,hull)
 aa,bb=hull,G
 while bb:
    bb=bb/bb.c[-1]
    aa,bb=bb,aa.div(bb)[1]
 return aa.degree()
def params(p,e,a):
 I1=J((T*p).c,e);I2=J((T*T*p).c,e);P2=P0([q*2**i for i,q in enumerate(p.c)])
 l1=2*P2-4*p;l0=8*p-5*P2
 B=2*a**2*(a-T)*(I2-2*T*I1);G=B*T*(l1*a+l0*T)+4*T*a*(I2-a*I1)*(T**3*p(a)-p*a**2*(2*T-a))
 h0,h1,h2=P0(-p.c[0]),-p.c[0]-p.c[1]*T,T**3*p.c[3]+p
 g0,g1,g2=4*G-B*(a-2*T)**2*l0,-4*G-B*(a-2*T)**2*l1,G
 n=h0*g2-h2*g0;d=h2*g1-h1*g2
 return (h0,h1,h2,n,d)
def exceptional(p,e,a):
 i1=J((T*p).c,e);i2=J((T*T*p).c,e);p2=p(2*a)
 K0=-2-a*derivative(p)(2*a)/p2;K1=2*(i2-a*i1)/(i2-2*a*i1)
 b=(2*K0+1+K1)/(K0+K1);m=p(a*b)/(b*b*(2-b))
 HH=P0([v*a**i for i,v in enumerate(p.c)])-m*T*T*(2-T)
 L,rm=HH.div(T-b);assert not rm
 return L/L.c[-1]
for ie,ia in permutations(range(5),2):
 e,a=roots[ie],roots[ia];pr=[r for r in roots if r!=e and r!=a];p=P0(monic(pr));D,C=compute(p,e,a)
 h0,h1,h2,n,d=params(p,e,a)
 Q,rm=D.div(D.gcd(T*n-a*d));assert not rm
 Q=Q/Q.c[-1]
 ds4=[mod((x-T)*(x-2*T)*(h0*T*T+h1*x*T+h2*x*x),C) for x in pr]
 ds3=[mod((x-T)*(x-2*T)*(x*d-T*n),Q) for x in pr]
 L=exceptional(p,e,a);dexc=[P0((x-2*a)*a*a*L(x/a)) for x in pr]
 z1=calc_one(p,e,a,pr,C,'four',ds4)
 print(ie,ia,'cubic surviving degrees',z1,flush=True)
 z2=calc_one(p,e,a,pr,T-a,'three',dexc)
 print(ie,ia,'exceptional surviving degrees',z2,flush=True)
 z3=calc_one(p,e,a,pr,Q,'three',ds3)
 print(ie,ia,'octic surviving degrees',z3,flush=True)
 assert (z1,z2,z3)==(0,0,0)
print('PASS all 60 characteristic-zero gates; no one-raw prefix survives for any of 20 ordered root choices.')
