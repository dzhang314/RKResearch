"""Reuse the independently exact-checked characteristic-zero divisor and original residue hosts; new q4 moment-law scale plane."""
if not __debug__:
    raise RuntimeError("Run without Python optimization.")
from pathlib import Path
from math import factorial
import importlib.util
p=Path(__file__).resolve().parent.parent/'erk12-late-surplus-two-three-zero-tap-exclusion'/'check.py'
spec=importlib.util.spec_from_file_location('old_exact',p)
old=importlib.util.module_from_spec(spec);spec.loader.exec_module(old)
def momline(C,Q,z,r,t):
    X=Q.gen();I=lambda P:Q([C.zero()]+[v*C(i+1).inverse() for i,v in enumerate(P.coeffs())])
    P=3*z*z-15*z+20
    S5=-(X*(z-2)**2+z*z-7*z+12)*P.inverse();La=5*S5+3+z
    K=X*(X-2)*(X-z);Er=(X-1)*K;E=(X-r)*Er
    D=(r+La)*C(5).inverse();B=I(Er);Bs=I(X*Er)+La*B
    if D(r)==0 or Bs(r)==0:return ('bad:D,Bs',None)
    mr=-Bs(r)/D(r);Cs=K(r)**2/(2*mr);V=r+r*(r-1)*(2*z+1-3*r-5*Cs);tau=V*(r-2)*(r-z)/mr
    if V==C.zero() or tau==C.zero():return 'bad:tau',None
    pstar=-K*K.derivative()-5*Cs*Er+5*tau*B
    assert pstar(C(2))==-4*tau/C(3) and E(C(2))==0
    ps=[I(v) for v in (pstar,E)];w=[2,3,4,5]
    m=lambda q,j:sum((v*t**(-i)*C(factorial(i)*factorial(j))/C(factorial(i+j+1)) for i,v in enumerate(q.coeffs())),C.zero())/C(w[j-2])
    aa,bb=[[m(v,j) for j in range(2,6)] for v in ps]
    W=lambda i,j:aa[i]*bb[j]-aa[j]*bb[i]
    A,B,Cc,Dd,Ee,Gg=W(2,3),-W(1,3),W(1,2),W(1,2)+W(0,3),-W(0,2),W(0,1)
    det=A*(Dd*Gg-Ee*Ee)-B*(B*Gg-Ee*Cc)+Cc*(B*Ee-Dd*Cc)
    print('four-adjoint scale-plane field degree',C.degree(),'determinant norm',det.norm(),flush=True)
    return ('hermite excluded' if det!=C.zero() else 'hermite survivor'),det
# Small boundary fields with no discriminant or second-X-root assumption.
old.guards=[]
for i in (0,1):
    H=old.KK(old.hlist[i])
    hs=[H.raw(q)[0] for q in old.Rpol]; rr=H.gcd(*hs)
    assert len(rr)-1==[0,6][i]
    H.do(True)
H=old.KK(old.hlist[2]); raw=H.gcd(*[H.raw(q)[0] for q in old.Rpol]); assert len(raw)==11
fac,rem=H.K.quo(raw,H.gcd(raw,H.K.tr([c*(i+1) for i,c in enumerate(raw[1:])]))); assert not rem
assert H.K.mon(fac)==[-H.one,H.one]
print('last small field: literal r=1, no formal root-discriminant assumption')
for i in (3,4): old.KK(old.hlist[i]).do(False)
old.momline=momline
old.mod_results()


"""Fixed host-quadratic exclusion at the inherited G20 place.""" 
if not __debug__:
    raise RuntimeError("Run without Python optimization.")
from functools import reduce
def tr(a):
 a=[x%P for x in a]
 while len(a)>1 and not a[-1]:a.pop()
 return a
def add(a,b):return tr([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])
def sc(a,s):return tr([x*s for x in a])
def sub(a,b):return add(a,sc(b,-1))
def mul(a,b):
 z=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):z[i+j]=(z[i+j]+x*y)%P
 return tr(z)
def div(a,b):
 a=tr(a); q=[0]*max(1,len(a)-len(b)+1)
 while any(a) and len(a)>=len(b):
  k=a[-1]*pow(b[-1],-1,P)%P;d=len(a)-len(b);q[d]=k
  a=sub(a,[0]*d+sc(b,k))
 return tr(q),a
def ev(a,x):return reduce(lambda v,c:(v*x+c)%P,a[::-1],0)
def comp(a,b):return reduce(lambda v,c:add(mul(v,b),[c]),a[::-1],[0])
def invmod(a,b):
 x,y,s,u=b,a,[0],[1]
 while any(y):
  q,z=div(x,y); x,y,s,u=y,z,u,sub(s,mul(q,u))
 assert len(x)==1 and x[0]
 return div(sc(s,pow(x[0],-1,P)),b)[1]
def gcd(a,b):
 while any(b):a,b=b,div(a,b)[1]
 return sc(a,pow(a[-1],-1,P))
def evaluate(P0,t,z,known,expected=None):
 global P
 P=P0
 F=[0,-1,20,-120,300,-330,132]
 L=[sum(F[n]*pow(n-i,-1,P) for n in range(i+1,len(F)))%P for i in range(len(F)-1)]
 Ft=F[:];Ft[0]-=1
 q,rr=div(Ft,[-1,1]);assert rr==[0]
 L=sub(L,sc(q,pow(42,-1,P)))
 def W(y):return -y**3*(3*y*y-15*y+20)*pow(12,-1,P)%P
 def Qval(y):return ev(F,t*y%P)*pow(W(y),-1,P)%P
 slope=(Qval(z)-Qval(2))*pow(t*(z-2)%P,-1,P)%P
 Q=tr([Qval(2)-2*t*slope,slope])
 Fr=comp(F,[1,-1]);Qr=comp(Q,[1,-1]);Lr=sc(comp(L,[1,-1]),-1)
 assert len(Qr)==2 and gcd(Fr,Qr)==[1]
 E=reduce(lambda f,y:mul(f,[-(1-y),1]),known,[1]);assert len(E)==8 and len(set(known))==7
 A=div(mul(mul(Lr,E),invmod(Qr,Fr)),Fr)[1]
 S=[div([0]*j+A,Fr)[1] for j in (4,3,2)]
 qs=[]
 for d in (4,5):qs.append(tr([(v[d] if d<len(v) else 0)*m for v,m in zip(S,(1,-2,1))]))
 print('p',P,'E roots',known,'Q',Q,'W',A,'quadratics',qs,'gcd',gcd(*qs))
 assert len(qs[0])==3 and len(qs[1])==3 and gcd(*qs)==[1]

evaluate(1019,1009,651,[0,999,623,79,287,199,904])
