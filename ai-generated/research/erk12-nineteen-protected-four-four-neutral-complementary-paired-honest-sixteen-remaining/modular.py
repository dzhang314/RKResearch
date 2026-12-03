"""Independent finite-slice audit from the complete scaled tail tableau, not
the characteristic-zero proof. Computes ranks over every fixed-clock ordering."""
import sys
from itertools import permutations,combinations
from flint import nmod_poly
def setup(p,perm):
  roots=[x for x in range(p) if (132*x**5-330*x**4+300*x**3-120*x**2+20*x-1)%p==0]
  assert len(roots)==5
  div=lambda a,b:a*pow(b%p,-1,p)%p
  nodes=[0]+roots+[1]
  def pol(xs):
    f=nmod_poly([1],p)
    for x in xs:f*=nmod_poly([-x%p,1],p)
    return f
  def card(x,sub):
    f=pol(j for j in sub if j!=x)
    return f*div(1,int(f(x)))
  l={i:card(i,nodes) for i in roots}
  J=lambda f,i:int(f.integral()(i))
  b={i:J(l[i],1) for i in roots}
  F=pol(j for j in nodes if j!=1)
  G={i:J(F,i) for i in roots}
  a,q,c,d,e=perm
  x,y,v,t=1-e,1-d,1-c,1-q
  tau=div(-t,3*y-2*t);chi=div(y*(3*x-2*t),x*(3*y-2*t))
  E=lambda s:(div(s,3)+tau*div(2*y-3*x,3*x)*(s-x))%p
  D=lambda s:(tau*(s-x))%p
  Fa=pol(i for i in nodes if i not in (a,1))
  K={i:div(J(Fa,i)-div(G[i]*J(Fa,a),G[a]),int(Fa(a))) for i in (q,c,d,e)}
  Bd=div(b[d]*y*y*K[d],2*chi);Be=div(b[e]*x*x*K[e],2)
  C=lambda z:div(2*(Bd*(y-t)*(y-z)+Be*(x-t)*(x-z)),K[c]*(v-t))
  Q=lambda z:div(2*(Bd*(y-v)*(y-z)+Be*(x-v)*(x-z)),t-v)
  hD=div(-b[d]*y*y,chi);hE=-b[e]*x*x
  Gamma=div(b[q]*t*t,2)
  # response of H,d,e to three target readings
  M=[[b[q]*t, div(b[d]*y,hD), div(b[e]*x,hE)],
     [b[q]*t*t, div(b[d]*y*y,hD), div(b[e]*x*x,hE)],
     [0,1,1]]
  def inv(M):
    N=[[u%p for u in row]+[int(i==j) for j in range(len(M))] for i,row in enumerate(M)]
    for j in range(len(N)):
      k=next(i for i in range(j,len(N)) if N[i][j]);N[j],N[k]=N[k],N[j]
      N[j]=[div(u,N[j][j]) for u in N[j]]
      for i in range(len(N)):
        if i!=j:N[i]=[(a-N[i][j]*b)%p for a,b in zip(N[i],N[j])]
    return [r[len(N):] for r in N]
  Mi=inv(M)
  def eval0(z,order):
    B=div(b[c]*(v-z),C(z)); zh=div(K[q]*(t-z),Q(z));hc=div(C(z),v-z)
    ss=dict(C=v,R=t,I=z,H=t,D=y,E=x);bet=dict(C=B,R=0,I=0,H=b[q],D=div(b[d],hD),E=div(b[e],hE));hu=dict(C=1,R=1,I=1,H=0,D=1,E=1)
    ga={u:div(hu[u]+bet[u]*s*s,2) for u,s in ss.items()}
    ks=dict(C=0,I=0,R=-zh,H=1,D=0,E=0)
    pp=lambda s:(s-x)*(s-y)%p
    # selector values in normalized variables J_R=1,J_H=zh; compensate on I,C,D,E for grade6, I,D,E for grade7
    def sel(rows):
      return {u:1 if u=='R' else zh if u=='H' else -int(card(ss[u]%p,[ss[j]%p for j in rows])(t))%p if u in rows else 0 for u in ss}
    Z6=sel('ICDE');Z7=sel('IDE')
    # physical honest scalar numerical values for models
    def model(Z):
      return (l[c]*div(Z['C'],hc)+l[q]*zh+l[d]*div(Z['D'],hD)+l[e]*div(Z['E'],hE))
    P6,P7=map(model,(Z6,Z7))
    def first(P,i):return (J(P,i)-div(J(P,a)*G[i],G[a]))%p
    def second(P,i):return (J(P,i)-G[i]*(div(J(P,a)*(i-c),G[a]*(a-c))+div(J(P,c)*(i-a),G[c]*(c-a))))%p
    def build(L):
      A={(i,j):0 for i in ss for j in ss}
      for k,(i,j) in enumerate(((1,0),(2,0),(2,1))):
        A[order[i],order[j]]=L[k]
      for j in order:
        s=ss[j]
        terms=[ga[j],(bet[j]*div(s**3,3)+E(s))%p,D(s)]
        for i in order:
          for k,ii in enumerate((bet[i]*ss[i],bet[i]*ss[i]**2,hu[i])):terms[k]-=A[i,j]*ii
        for i,row in zip('HDE',Mi):
          A[i,j]=sum(u*w for u,w in zip(row,terms))%p
      j='H';s=t; dh=div(b[q]*div(s**3,3)-x*Gamma,(y-x)*bet['D']*y)
      A['D','H']=dh;A['E','H']=div(Gamma-bet['D']*y*dh,bet['E']*x)
      A['E','D']=div(ga['D'],bet['E']*x)
      def r(m,j):return (sum(ga[i]*ss[i]**(m-1)*A[i,j] for i in ss)-ga[j]*div(ss[j]**m,m+2))%p
      def adv(Z,j):return sum(A[j,i]*Z[i] for i in ss)%p
      ans={}
      for S,i,h in [('C',c,hc),('H',q,1),('D',d,hD),('E',e,hE)]:
        ans['f'+S]=(adv(Z6,S)-h*first(P6,i))%p
        if S!='C':
          ans['g'+S]=(adv(Z7,S)-h*(second(P7,i)+div(adv(Z7,'C')*G[i]*(i-a),hc*G[c]*(c-a))))%p
      for m in [2]:
        def norm(j):
          s=ss[j]
          return div(r(m,j)-ks[j]*r(m,'H')-div(r(m,'D')*(s-x),y-x),pp(s))
        n0,n1,n2=(norm(j) for j in order);s0,s1,s2=(ss[j] for j in order)
        ans['r01']=(n0-n1)%p;ans['r12']=(n1-n2)%p
      return ans
    const=build([0]*3); ds=[build([int(i==j) for j in range(3)]) for i in range(3)]
    return {k:[(d[k]-v)%p for d in ds]+[v] for k,v in const.items()}
  eval0.T=lambda zz: C(zz)*Q(zz)*(zz-v)*(zz-y)*(zz-x)%p
  eval0.factors=[C,Q,lambda z:z-v,lambda z:z-y,lambda z:z-x,lambda z:z-t]
  return eval0
def det(M,p):
  M=[r[:] for r in M];d=1
  for j in range(len(M)):
    k=next((i for i in range(j,len(M)) if M[i][j]%p),None)
    if k is None:return 0
    if k!=j:M[k],M[j]=M[j],M[k];d=-d
    pivot=M[j][j];d=d*pivot%p
    for i in range(j+1,len(M)):
      f=M[i][j]*pow(pivot,-1,p)%p
      for h in range(j+1,len(M)):M[i][h]=(M[i][h]-f*M[j][h])%p
  return d%p
def interp(xs,ys,p):
 res=nmod_poly([],p);f=nmod_poly([1],p)
 for x,y in zip(xs,ys):
  val=(y-int(res(x)))*pow(int(f(x)),-1,p)%p
  res+=f*val;f*=nmod_poly([-x%p,1],p)
 return res

def sweep(p):
    roots=[x for x in range(p) if (132*x**5-330*x**4+300*x**3-120*x**2+20*x-1)%p==0]
    assert len(roots)==5
    out=[0]*4;products=[1]*4
    for perm in permutations(roots):
        F=setup(p,perm)
        grid=[i for i in range(p) if F.T(i)][:43]
        assert len(grid)==43
        for j,order in enumerate(['ICR','RCI','IRC','RIC']):
            ds=[[],[]]
            for z in grid:
                M=F(z,order)
                for l,keys in zip(ds,[['fC','fH','gH','r01'],['fC','fH','r01','r12']]):
                    l.append(det([M[k] for k in keys],p)*pow(F.T(z),4,p)%p)
            pp=[]
            for d in ds:
                f=interp(grid[:41],d[:41],p)
                assert all(int(f(i))==y for i,y in zip(grid[41:],d[41:]))
                for g in F.factors:
                    g=nmod_poly([g(0)%p,(g(1)-g(0))%p],p)
                    if g.degree()<1:continue
                    while f and f%g==0:f=f//g
                pp.append(f)
            rr=int(pp[0].resultant(pp[1]))%p
            if rr:
                out[j]+=1;products[j]=products[j]*rr%p
    print(p,'coprime ordered tuples',*out,'products over nonzero resultants',*products)

if __name__=='__main__':
    sweep(479)
