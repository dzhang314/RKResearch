"""Genuine fixed fourth/height rank-loss projective shapes under the actual silent eighth law."""
from star import *
from rank_loss import fixed_inputs,interpol,padres,exceptional
from modular_receipt import TR,assemble
from chronology import joint
def go(p,v):
 _,_,fs=exceptional();un=[]
 for j,(n,tt,i) in enumerate(fs):
  ff=[]
  for sf,K,P,s,t,data in fixed_inputs(n,tt,p,v):
   A,B,_,C,L,Y,e,z,TC,TL=data;A,B,Y=A[0],B[0],Y[0];pegs=[A,B,s,Y];X=P.gen();o=K.one();phi=X**3-4*X**2-X+2
   assert all(not (a-b).is_zero() for k,a in enumerate(pegs+[t]) for b in (pegs+[t])[k+1:])
   node=P.one()
   for k in pegs:node*=X-k
   def ell(a,b):
    S=a*C+b*L;T=a*TC+b*TL;vv=[S(k) for k in pegs];prs=o
    for z in vv:prs*=z
    R=P.zero()
    for i,k in enumerate(pegs):
     pp=o
     for ii,v0 in enumerate(vv):
      if ii!=i:pp*=v0
     L0=node//(X-k);R-=pp*T(k)**2*L(k)/L0(k)*L0
    W,rr=divmod(prs*T*T*L+S*R,node);assert rr.is_zero()
    J,rr=divmod(W(t-X)-W(t),X);assert rr.is_zero()
    H=2*S(t-X)*T(t)-(1+2*X-X**2)*S(t)*T(t-X)
    return (W(t),padres(phi,J,3,3,K),padres(phi,H,3,4,K))
   grade=(6,18,6);samp=[K(i) for i in range(20)];vals=[ell(o+a,a) for a in samp];inf=ell(o,o)
   eq=[interpol(P,samp[:-1],row[:-1]) for row in zip(*vals)];assert all(m(samp[-1])==w and m[d]==h and m.degree()<=d for m,d,h,w in zip(eq,grade,inf,vals[-1]))
   dg=eq[0].gcd(eq[1]).gcd(eq[2]);masks=[P([C(k),C(k)+L(k)]) for k in pegs]+[P([TC[2],TC[2]+TL[2]]),P([o,o]),X]
   print('rank plane',p,v,j,n.degree(),sf.degree(),[(e.degree(),g) for e,g in zip(eq,grade)],dg.degree(),[dg.gcd(m).degree() for m in masks],all(z.is_zero() for z in inf),flush=True)
   if dg.degree() or all(z.is_zero() for z in inf):un.append((j,sf.degree(),dg.degree()))
   anchor=next(a for a,k in zip(eq,grade) if a.degree()==k);ff.append((sf,joint(K,anchor,eq,p)))
  nmod=M([int(a) for a in n.coeffs()],p);assert nmod.degree()==n.degree() and nmod.gcd(nmod.derivative()).degree()==0;assemble(p,nmod/nmod.leading_coefficient(),ff,'rank'+str(j)+('P' if v>=0 else 'M'),'fullProjectiveShape')
  print('true exceptional rank-loss summary',p,v,j,n.degree(),un,flush=True)
 assert not un;return un
if __name__=='__main__':go(65537,4080)
