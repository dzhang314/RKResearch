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

# inherited actual algebraic G30 zero-eighth;
evaluate(1021,32,183,[0,64,751,3,82,205,941])
# H35 singular ninth
evaluate(1013,963,3,[0,913,863,813,449,822,348])
# H230 singular tenth
evaluate(1009,205,384,[0,410,18,899,221,746,294])
# generic M135
evaluate(1009,1004,6,[0,999,979,74,868,728,252])
# Regular x=1 old-third-clock finite field
evaluate(1049,254,740,[0,508,189,302,254,781,18])
