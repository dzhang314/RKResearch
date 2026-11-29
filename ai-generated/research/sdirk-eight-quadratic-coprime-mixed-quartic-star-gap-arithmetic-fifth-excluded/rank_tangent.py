"""Second original point on the strict transforms at (B0,FC): a jet along the genuine T(t)=0 tangent."""
from selective_removal import *
class Tangent:
 def __init__(self,loc,guard):
  self.l=loc;rf=next(iter(rows_y(guard).values()));P=loc.taylor(rf,0);Q=loc.taylor(rf,1);t,rem=divmod(P,loc.n);assert not rem
  E=NF(loc.n);pseudo=E.mul(-U(t)%E.n,E.iv(U(Q)%E.n));C,D=qrep(pseudo,loc.n) if pseudo else (U([]),U([1]));self.C=C.numer()*loc.n;self.D=D.numer();assert int(C.denom())==int(D.denom())==1
 def val(self,q,cap):
  ans=cap+1
  for rr in rows_y(q).values():
   vals=[self.l.taylor(rr,k) for k in range(min(cap,len(rr)-1)+1)]
   for j in range(min((ans-1)//2,cap//2,len(vals)-1)+1):
    L=min(cap-2*j,len(vals)-j-1);t=sum((comb(j+l,j)*vals[j+l]*self.C**l*self.D**(L-l) for l in range(L+1)),Z([]));v=2*j
    while v<ans and v<=cap:
     if not t:v=cap+1;break
     a,b=divmod(t,self.l.n)
     if b:break
     t=a;v+=1
    ans=min(ans,v)
    if not ans:return 0
  return ans
def run(i=5):
 n=sectors('fourth')[24][0];gs=source_guards();tau=-getcenter(24,n,gs)[0];loc=Local(n,tau);tan=Tangent(loc,gs['Tt']);qs=srcfacts(i);vals=[tan.val(q,7) for q in qs];assert max(vals)<8;w,s,a,b,f,r,t,v=vals;m=2*w+4*s-a-b;l=5*f+3*r-2*t-v;print('original weighted source orders at Tt tangent',i,24,vals,'second cumulative plane lower',m,l,flush=True);return m,l
if __name__=='__main__':run(int(os.environ.get('RK8_SITE','5')))
