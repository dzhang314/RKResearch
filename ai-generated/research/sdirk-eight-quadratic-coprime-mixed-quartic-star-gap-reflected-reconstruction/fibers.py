from chronology import *
class NF:
 def __init__(self,n):self.n=U(n);self.n/=self.n.leading_coefficient()
 def mul(self,a,b):return (a*b)%self.n
 def iv(self,a):
  h,u,_=a.xgcd(self.n);assert h.degree()==0;return u/h[0]
 def tr(self,a):
  a=list(a)
  while a and not a[-1]:a.pop()
  return a
 def mon(self,a):
  a=self.tr(a)
  if not a:return a
  z=self.iv(a[-1]);return [self.mul(x,z) for x in a]
 def rem(self,a,b):
  a=self.tr(a);b=self.mon(b)
  while len(a)>=len(b):
   k=len(a)-len(b);c=a.pop()
   for j,v in enumerate(b[:-1]):a[j+k]=a[j+k]-self.mul(c,v)
   a=self.tr(a)
  return a
 def gcd(self,a,b):
  a,b=self.tr(a),self.tr(b)
  while b:a,b=b,self.rem(a,b)
  return self.mon(a)
def nform(q):return scalar(q)
@lru_cache(None)
def exceptional():
 A,B,H,C,L,Y,E,D,e,z,TC,TL,FC,FL,S,T,bs=head();hs=un(H).numer();print('source zero-fourth cubic',hs,flush=True);nf=NF(hs)
 zz=nf.gcd(oldg(e,hs),oldg(z,hs));print('intersection on zero fourth of fifth slope and constant',len(zz)-1,zz,flush=True)
 out=[]
 for j,G in enumerate(bs):
  rr=FC.resultant(G,2);fs=un(rr).numer().factor()[1];print('exact rank loss primitive fourth factors',j,[(n.degree(),k) for n,k in fs],flush=True)
  for n,k in fs:
   if n.degree()==3 and not hs%n:continue
   a=NF(n);root=a.gcd(oldg(FC,n),oldg(G,n));print('original rank-loss local common height degree',j,n.degree(),len(root)-1,flush=True)
   if len(root)==2:out.append((n,-root[0],j))
   else:assert len(root)==1
 return hs,zz,out
if __name__=='__main__':exceptional()
