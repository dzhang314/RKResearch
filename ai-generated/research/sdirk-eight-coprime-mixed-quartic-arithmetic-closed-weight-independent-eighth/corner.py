"""Exact finite jets at the fourth roots of the leading graph coefficient and terminal infinity."""
from jets import *
def join():
 E,s,v=fields()[0];n=E.n;R=fmpq_mpoly_ctx.get(('S','A'));ss,x=R.gens()
 n2=sum((q*ss**i for i,q in enumerate(n.coeffs())),R.constant(0));y=x-ss;phi=y**3-4*y*y-y+2;N=n2.resultant(phi,0);d=N.to_dict();m=Qq([d.get((0,i),0) for i in range(1+N.degrees()[1])]);assert m.degree()==12 and len(m.factor()[1])==1 and m.factor()[1][0][1]==1
 F=NF(m);tt=Qq([0,1]);a=[[Qq([q]) for q in n.coeffs()],[tt**3-4*tt**2-tt+2,-3*tt*tt+8*tt+1,3*tt-4,Qq([-1])]];k=F.gcd(*a);assert len(k)==2;S=-k[0];U=tt-S;assert not (U**3-4*U**2-U+2)%m
 def conv(q):
  z=Qq([])
  for a in reversed(q.coeffs()):z=F.mul(z,S)+a
  return z
 assert not conv(n) and F.mul(conv(v),conv(v))==2;return F,U,conv
def run():
 E,u,cv=join();z=Qq([]);N=7;o=Qq([1]);mons=[(i,n-i) for n in range(N) for i in range(n+1)];dim=len(mons);gens=[]
 for idx in range(3):
  h={}
  for i,j in mons:
   h[i,j]=sum((E.mul(cv(q[0]),u**k) for k,q in enumerate(jit(0,idx,i,j,True)) if q),z)%E.n
  gens.append(h)
 for i,j in ((0,1),(0,2),(1,2)):
  piv={}
  for h in [gens[i],gens[j]]:
   for a,b in mons:
    ar=[h.get((k-a,l-b),z) for k,l in mons]
    for k in range(dim):
     w=ar[k]
     if not w:continue
     if k not in piv:
      a0=E.iv(w);piv[k]=[E.mul(a0,p) if p else z for p in ar];break
     ar=[x-E.mul(w,y) if y else x for x,y in zip(ar,piv[k])]
  nd=dim-len(piv);print('actual absolute field, m^7 truncated local dimension on full (s,t=infinity) fiber',i,j,E.n.degree(),dim,nd,flush=True);assert nd>=10
if __name__=='__main__':run()
